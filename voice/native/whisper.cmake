# whisper-rs-sys 0.15.0 / whisper.cpp 1.8.3. Compile private build-tree
# copies only. Never change Cargo's registry or vendor a second GGML.
include_guard(GLOBAL)
cmake_minimum_required(VERSION 3.19)

function(coder_voice_source target path hash)
    get_target_property(dir ${target} SOURCE_DIR)
    get_target_property(sources ${target} SOURCES)
    set(input "${dir}/${path}")
    set(output "${CMAKE_CURRENT_BINARY_DIR}/coder-${path}")
    file(SHA256 "${input}" actual)
    if(NOT actual STREQUAL hash OR NOT path IN_LIST sources)
        message(FATAL_ERROR "Review Coder's voice optimizations for changed ${path}")
    endif()
    file(READ "${input}" src)
    if(target STREQUAL "whisper")
        # Language detection has already filled kv_cross for window zero.
        # Keep the decision on the stack, not in the reusable Whisper state.
        string(REPLACE "// auto-detect language if not specified"
            "bool reuse_detection = false;" src "${src}")
        string(REPLACE "params.language = whisper_lang_str(lang_id);" [=[params.language = whisper_lang_str(lang_id);
        reuse_detection = params.offset_ms == 0 && params.audio_ctx == 0 && state->exp_n_audio_ctx == 0
            && !params.encoder_begin_callback && !params.progress_callback && !params.abort_callback;]=] src "${src}")
        string(REPLACE "if (!whisper_encode_internal(*ctx, *state, seek,"
            "if (!reuse_detection && !whisper_encode_internal(*ctx, *state, seek," src "${src}")
        string(REPLACE "// if there is a very short audio segment left to process"
            "reuse_detection = false;\n        // if there is a very short audio segment left to process" src "${src}")
    else()
        # MPP requires M or N divisible by 16. Keep the capability check and
        # its fallback for both F16 and BF16; do not force hardware support.
        string(REPLACE "matmul2d_descriptor(8, 8, dynamic_extent)"
            "matmul2d_descriptor(16, 16, dynamic_extent)" src "${src}")
        string(REPLACE "dextents<int32_t, 2>(4, 4)"
            "dextents<int32_t, 2>(16, 16)" src "${src}")
    endif()
    file(CONFIGURE OUTPUT "${output}" CONTENT "@src@" @ONLY)
    list(REMOVE_ITEM sources "${path}")
    set_property(TARGET ${target} PROPERTY SOURCES ${sources} "${output}")
    target_include_directories(${target} PRIVATE "${dir}")
endfunction()

function(coder_voice_backend)
    coder_voice_source(whisper whisper.cpp d1e041704c12e20b8eb9596632db3b3b31046348dbb0e493f8a5ab8edd5f4376)
    if(TARGET ggml-metal)
        coder_voice_source(ggml-metal ggml-metal-device.m 568c08dab4df586ddb68cae95b36cf84e8fc80b34757a9d243ede4cb5f9d5280)
    endif()
endfunction()
cmake_language(DEFER CALL coder_voice_backend)
