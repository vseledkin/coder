FROM python:3.13-slim-bookworm
RUN useradd -m runner && mkdir /app && chown runner /app
WORKDIR /app
COPY provider.py /opt/provider.py
USER runner
ENTRYPOINT ["/bin/sh","-c","python3 /opt/provider.py & exec \"$@\"","entrypoint"]
