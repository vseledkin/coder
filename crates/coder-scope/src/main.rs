//! Explore local Sigil definitions and synthetic Coder Scope replays.

// Rust guideline compliant 2026-08-12

mod camera;
mod definition;
mod diagram;

use coder_observe::{Phase, Replay};
use definition::Definitions;
use diagram::{DefinitionPane, LILAC, MINT, Pane, number, style};
use eframe::egui::{self, Color32, RichText, Ui, vec2};
use std::time::Duration;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Example {
    Pass,
    Fail,
    Interrupted,
    Coder,
    Loop,
}
impl Example {
    fn label(self) -> &'static str {
        match self {
            Self::Pass => "Brief / pass",
            Self::Fail => "Brief / fail",
            Self::Interrupted => "Brief / interrupted",
            Self::Coder => "coder.sgl",
            Self::Loop => "bounded-loop.sgl",
        }
    }
}

struct Scope {
    example: Example,
    defs: Definitions,
    agent: String,
    replay: Option<Replay>,
    cursor: u64,
    playing: bool,
    selected: String,
    visit: Option<u32>,
    query: String,
    left: DefinitionPane,
    right: Pane,
    stacked: bool,
}

impl Scope {
    fn new(example: Example) -> Self {
        let (defs, replay, agent, selected) = match example {
            Example::Pass | Example::Fail | Example::Interrupted => {
                let r = if example == Example::Interrupted {
                    Replay::interrupted()
                } else {
                    Replay::demo(example == Example::Fail)
                };
                (
                    Definitions::demo(r.revision.clone()),
                    Some(r),
                    "Brief",
                    "Brief.analyze",
                )
            }
            Example::Coder => (
                Definitions::checked(include_str!("../../../benchmarks/sigil/coder.sgl"))
                    .expect("bundled Coder graph must validate"),
                None,
                "Coder",
                "Coder.open",
            ),
            Example::Loop => (
                Definitions::checked(include_str!("../../../benchmarks/sigil/bounded-loop.sgl"))
                    .expect("bundled loop must validate"),
                None,
                "BoundedLoop",
                "BoundedLoop.copy",
            ),
        };
        let cursor = replay.as_ref().map_or(0, Replay::duration);
        Self {
            example,
            defs,
            agent: agent.into(),
            replay,
            cursor,
            playing: false,
            selected: selected.into(),
            visit: None,
            query: String::new(),
            left: DefinitionPane::default(),
            right: Pane::default(),
            stacked: false,
        }
    }
    fn select_visit(&mut self, id: u32) {
        let Some(r) = &self.replay else {
            return;
        };
        if r.revision != self.defs.revision {
            return;
        }
        let Some(v) = r.visible(self.cursor).find(|v| v.id == id) else {
            return;
        };
        let Some((agent, _)) = v.site.split_once('.') else {
            return;
        };
        let Some(site) = self
            .defs
            .graphs
            .get(agent)
            .and_then(|g| g.sites.iter().find(|n| n.name == v.site))
        else {
            return;
        };
        if self.agent != agent {
            self.left.pane.reset();
        }
        self.agent = agent.into();
        self.selected = v.site.clone();
        self.visit = Some(id);
        self.left.pane.focus = Some(site.pos);
    }
    fn advance(&mut self, ms: u64) {
        if self.playing
            && let Some(r) = &self.replay
        {
            self.cursor = self.cursor.saturating_add(ms).min(r.duration());
            self.playing = self.cursor < r.duration();
        }
    }
    fn switch(&mut self, next: Example) {
        if self.example == next {
            return;
        }
        if matches!(self.example, Example::Pass | Example::Fail)
            && matches!(next, Example::Pass | Example::Fail)
        {
            self.example = next;
            self.replay = Some(Replay::demo(next == Example::Fail));
        } else {
            let stacked = self.stacked;
            *self = Self::new(next);
            self.stacked = stacked;
        }
    }
    fn header(&mut self, ui: &mut Ui) {
        ui.add_space(7.);
        ui.horizontal_wrapped(|ui| {
            ui.heading(RichText::new("◈  Coder Scope").color(LILAC));
            ui.separator();
            for ex in [
                Example::Pass,
                Example::Fail,
                Example::Interrupted,
                Example::Coder,
                Example::Loop,
            ] {
                if ui
                    .selectable_label(ex == self.example, ex.label())
                    .clicked()
                {
                    self.switch(ex);
                }
            }
            ui.separator();
            if ui.checkbox(&mut self.stacked, "Stack panes").changed() {
                self.left.pane.reset();
                self.right.reset();
            }
            ui.label(
                RichText::new(if self.replay.is_some() {
                    "SYNTHETIC  /  OFFLINE"
                } else {
                    "CHECKED  /  DEFINITION ONLY"
                })
                .color(MINT)
                .monospace(),
            );
        });
        if let Some(r) = &self.replay {
            let end = r.duration();
            ui.horizontal_wrapped(|ui| {
                if ui
                    .button(if self.playing {
                        "Pause view"
                    } else if self.cursor == end {
                        "Replay"
                    } else {
                        "Play"
                    })
                    .clicked()
                {
                    if self.cursor == end {
                        self.cursor = 0;
                    }
                    self.playing = !self.playing;
                }
                if ui.button("Start").clicked() {
                    self.cursor = 0;
                    self.playing = false;
                }
                ui.spacing_mut().slider_width = (ui.available_width() * 0.45).max(100.);
                if ui
                    .add(egui::Slider::new(&mut self.cursor, 0..=end).show_value(false))
                    .changed()
                {
                    self.playing = false;
                }
                ui.monospace(format!("{:4} / {end} ms", self.cursor));
                let (text, color) = match r.visible(self.cursor).last().map(|v| v.at(self.cursor)) {
                    Some(Phase::Verified) => style(Phase::Verified),
                    Some(Phase::Failed) => style(Phase::Failed),
                    Some(Phase::Cancelled) => style(Phase::Cancelled),
                    _ => ("Not verified", Color32::LIGHT_GRAY),
                };
                ui.colored_label(color, text);
            });
        }
        ui.add_space(5.);
    }
    fn program(&mut self, ui: &mut Ui) {
        ui.horizontal_wrapped(|ui| {
            ui.heading("Program");
            let mut agent = self.agent.clone();
            egui::ComboBox::from_id_salt("agent")
                .selected_text(&agent)
                .show_ui(ui, |ui| {
                    for name in self.defs.graphs.keys() {
                        ui.selectable_value(&mut agent, name.clone(), name);
                    }
                });
            if self.agent != agent {
                self.open(agent);
            }
            if self.replay.is_none() {
                if ui.checkbox(&mut self.left.fold, "Fold exits").changed() {
                    self.left.pane.reset();
                }
                ui.checkbox(&mut self.left.data, "Bindings");
            }
        });
        let graph = &self.defs.graphs[&self.agent];
        ui.horizontal(|ui| {
            let edit = ui.add(
                egui::TextEdit::singleline(&mut self.query)
                    .hint_text("Find site or operation")
                    .desired_width(158.),
            );
            if (ui.button("Find next").clicked()
                || edit.lost_focus() && ui.input(|i| i.key_pressed(egui::Key::Enter)))
                && !self.query.is_empty()
            {
                let from = graph
                    .sites
                    .iter()
                    .position(|n| n.name == self.selected)
                    .map_or(0, |i| i + 1);
                let needle = self.query.to_lowercase();
                if let Some(n) = graph
                    .sites
                    .iter()
                    .cycle()
                    .skip(from)
                    .take(graph.sites.len())
                    .find(|n| {
                        format!("{} {}", n.name, n.kind)
                            .to_lowercase()
                            .contains(&needle)
                    })
                {
                    if n.exit {
                        self.left.fold = false;
                    }
                    self.selected = n.name.clone();
                    self.visit = None;
                    self.left.pane.focus = Some(n.pos);
                }
            }
        });
        if let Some((index, open)) =
            self.left
                .draw(ui, graph, self.replay.as_ref(), self.cursor, &self.selected)
        {
            let n = &graph.sites[index];
            self.selected = n.name.clone();
            self.visit = None;
            if open && let Some(child) = n.child.clone() {
                self.open(child);
            }
        }
    }
    fn open(&mut self, agent: String) {
        self.selected = self.defs.graphs[&agent]
            .sites
            .iter()
            .find(|n| n.pos == egui::Pos2::ZERO)
            .map_or_else(String::new, |n| n.name.clone());
        self.agent = agent;
        self.visit = None;
        self.left.pane.reset();
    }
    fn activity(&mut self, ui: &mut Ui) {
        ui.horizontal_wrapped(|ui| {
            ui.heading("Activity");
            if let Some(r) = &self.replay {
                let count = r
                    .visible(self.cursor)
                    .filter(|v| v.site == self.selected)
                    .count();
                ui.colored_label(LILAC, format!("{count} linked visits"));
                ui.label("·  Synthetic timeline");
            }
        });
        if let Some(replay) = &self.replay {
            if let Some(id) =
                diagram::activity(ui, &mut self.right, replay, self.cursor, &self.selected)
            {
                self.select_visit(id);
            }
        } else {
            ui.add_space(16.);
            ui.label("No replay attached. This view never runs the program.");
            ui.separator();
            let graph = &self.defs.graphs[&self.agent];
            if let Some(index) = graph.sites.iter().position(|n| n.name == self.selected) {
                let node = &graph.sites[index];
                ui.heading(&node.kind);
                ui.label(format!(
                    "{} · line {}",
                    node.name,
                    node.line.unwrap_or_default()
                ));
                if let Some(child) = node.child.clone()
                    && ui.button(format!("Open {child}")).clicked()
                {
                    self.open(child);
                    return;
                }
                ui.separator();
                ui.strong("Outcomes and dependencies");
                egui::ScrollArea::vertical().show(ui, |ui| {
                    for link in graph
                        .links
                        .iter()
                        .filter(|e| e.from == index || e.to == index)
                    {
                        let other = &graph.sites[if link.from == index {
                            link.to
                        } else {
                            link.from
                        }];
                        let dir = if link.from == index { "→" } else { "←" };
                        if ui
                            .link(format!(
                                "{} {dir} {} · {}",
                                link.label, other.name, other.kind
                            ))
                            .clicked()
                        {
                            self.selected = other.name.clone();
                            self.left.pane.focus = Some(other.pos);
                            if other.exit {
                                self.left.fold = false;
                            }
                        }
                    }
                });
            }
        }
    }
    fn details(&mut self, ui: &mut Ui) {
        ui.horizontal_wrapped(|ui| {
            ui.label(RichText::new(&self.selected).strong().color(LILAC));
            ui.monospace(format!("rev {}", &self.defs.revision[..12]))
                .on_hover_text(&self.defs.revision);
            if let Some(r) = &self.replay {
                for v in r.visible(self.cursor).filter(|v| v.site == self.selected) {
                    if ui
                        .selectable_label(
                            self.visit == Some(v.id),
                            format!("#{} · lane {}", v.id, v.lane),
                        )
                        .clicked()
                    {
                        self.visit = Some(v.id);
                    }
                }
                if let Some(v) = r.visible(self.cursor).find(|v| Some(v.id) == self.visit) {
                    let (name, color) = style(v.at(self.cursor));
                    ui.colored_label(color, name);
                    if let Some(id) = v.retry_of {
                        ui.label(format!("Retry of #{id}"));
                    }
                    ui.label(format!(
                        "Parents {:?} · {} ms",
                        v.parents,
                        self.cursor.min(v.end) - v.start
                    ));
                    if self.cursor >= v.end {
                        ui.label(format!(
                            "In {} · cached {} · out {} · cost {}",
                            number(v.input),
                            number(v.cached),
                            number(v.output),
                            v.cost_nano
                                .map_or_else(|| "unknown".into(), |n| format!("{n} nUSD"))
                        ));
                    }
                }
            }
        });
        ui.weak("Drag to pan  ·  Wheel or pinch to zoom  ·  Click to link  ·  Double-click a composite to open  ·  Arrows / Home in focused pane");
    }
    fn show(&mut self, ui: &mut Ui) {
        self.advance(ui.input(|i| (i.stable_dt * 1000.).round() as u64));
        egui::Panel::top("toolbar").show(ui, |ui| self.header(ui));
        egui::Panel::bottom("details").show(ui, |ui| self.details(ui));
        let panel = if self.stacked {
            egui::Panel::top("program_top").default_size(ui.available_height() * 0.49)
        } else {
            egui::Panel::left("program_left").default_size(ui.available_width() * 0.39)
        };
        panel.resizable(true).show(ui, |ui| self.program(ui));
        egui::CentralPanel::default().show(ui, |ui| self.activity(ui));
        if self.playing {
            ui.ctx().request_repaint_after(Duration::from_millis(16));
        }
    }
}

impl eframe::App for Scope {
    fn ui(&mut self, ui: &mut Ui, _frame: &mut eframe::Frame) {
        self.show(ui);
    }
}

fn main() -> eframe::Result {
    let options = eframe::NativeOptions {
        viewport: egui::ViewportBuilder::default()
            .with_inner_size(vec2(1400., 820.))
            .with_min_inner_size(vec2(880., 540.)),
        ..Default::default()
    };
    eframe::run_native(
        "Coder Scope",
        options,
        Box::new(|cc| {
            let mut visuals = egui::Visuals::dark();
            visuals.panel_fill = Color32::from_rgb(25, 37, 49);
            visuals.selection.bg_fill = Color32::from_rgb(71, 58, 111);
            cc.egui_ctx.set_visuals(visuals);
            Ok(Box::new(Scope::new(Example::Pass)))
        }),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn replay_does_not_move_definitions_or_verify_an_answer() {
        let mut s = Scope::new(Example::Pass);
        let positions = |s: &Scope| {
            s.defs.graphs["Brief"]
                .sites
                .iter()
                .map(|n| n.pos)
                .collect::<Vec<_>>()
        };
        let before = positions(&s);
        s.cursor = 3600;
        s.advance(600);
        assert_eq!(s.cursor, 3600);
        let r = s.replay.as_ref().unwrap();
        assert_eq!(
            r.visible(s.cursor).last().unwrap().at(s.cursor),
            Phase::Returned
        );
        s.open("Analyst".into());
        s.select_visit(3);
        assert_eq!(s.agent, "Brief");
        assert_eq!(s.selected, "Brief.analyze");
        assert_eq!(
            s.replay
                .as_ref()
                .unwrap()
                .visible(s.cursor)
                .filter(|v| v.site == s.selected)
                .count(),
            2
        );
        s.playing = true;
        s.advance(600);
        assert_eq!(
            s.replay
                .as_ref()
                .unwrap()
                .visits
                .last()
                .unwrap()
                .at(s.cursor),
            Phase::Verified
        );
        s.switch(Example::Fail);
        assert_eq!(
            s.replay
                .as_ref()
                .unwrap()
                .visits
                .last()
                .unwrap()
                .at(s.cursor),
            Phase::Failed
        );
        assert_eq!(positions(&s), before);
    }
    #[test]
    fn stale_revision_or_future_visit_cannot_retarget_selection() {
        let mut s = Scope::new(Example::Pass);
        s.cursor = 399;
        s.select_visit(3);
        assert!(s.visit.is_none());
        s.cursor = 400;
        s.defs.revision = "0".repeat(64);
        s.select_visit(3);
        assert!(s.visit.is_none());
    }

    #[test]
    fn paint_all_examples_without_a_window() {
        let ctx = egui::Context::default();
        let mut s = Scope::new(Example::Pass);
        for example in [
            Example::Pass,
            Example::Fail,
            Example::Interrupted,
            Example::Coder,
            Example::Loop,
        ] {
            s.switch(example);
            for stacked in [false, true] {
                s.stacked = stacked;
                let input = egui::RawInput {
                    screen_rect: Some(egui::Rect::from_min_size(
                        egui::Pos2::ZERO,
                        vec2(1280., 760.),
                    )),
                    ..Default::default()
                };
                let mut out = ctx.run_ui(input, |ui| s.show(ui));
                // The test tessellates on the CPU without a GPU texture store.
                out.textures_delta.clear();
                assert!(!ctx.tessellate(out.shapes, out.pixels_per_point).is_empty());
            }
        }
    }
}
