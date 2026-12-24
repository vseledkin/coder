//! Explore local Sigil definitions and read-only activity in Coder Scope.

// Rust guideline compliant 2026-08-12

mod browser;
mod camera;
mod catalog;
mod definition;
mod diagram;
mod footer;
mod hud;
pub mod live;
#[cfg(test)]
mod pressure;
mod theme;

use coder_observe::{Phase, Replay};
use definition::Definitions;
use diagram::{DefinitionPane, Pane, number, style};
use eframe::egui::{self, RichText, Ui, vec2};
use std::time::Duration;
use theme::Palette;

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

fn linked_label(count: usize) -> String {
    format!("{count} linked visit{}", if count == 1 { "" } else { "s" })
}

struct Scope {
    example: Example,
    feed: Option<live::Feed>,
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
                Definitions::checked(live::SOURCE).expect("bundled Coder graph must validate"),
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
            feed: None,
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
        let palette = Palette::of(ui);
        ui.add_space(7.);
        ui.horizontal_wrapped(|ui| {
            if let Some(feed) = &mut self.feed {
                ui.label(if feed.alias.is_some() {
                    "coder.sgl  /  TERMINAL"
                } else {
                    "coder.sgl  /  SCRIPTED HOST"
                });
                if ui
                    .button(if feed.paused {
                        "Resume view"
                    } else {
                        "Pause view"
                    })
                    .clicked()
                {
                    feed.paused = !feed.paused;
                    ui.ctx().request_repaint();
                }
                ui.monospace(format!("through {}", feed.cursor()));
                if feed.alias.is_some() {
                    ui.monospace(format!(
                        "{}{} {}",
                        if feed.incomplete { "≥" } else { "" },
                        feed.iterations,
                        if feed.iterations == 1 {
                            "iteration"
                        } else {
                            "iterations"
                        }
                    ))
                    .on_hover_text(
                        "Observed Coder.edit entries · excludes retries and exhausted turns",
                    );
                }
                let mut locate = None;
                if let Some(v) = feed.active().or_else(|| feed.visits.values().next_back()) {
                    let (phase, color) = diagram::live_style(palette, v.phase);
                    let name = feed.name(v.site);
                    if ui
                        .button(RichText::new(format!("#{} {name} · {phase}", v.id)).color(color))
                        .on_hover_text("Locate current or latest visit in both graphs")
                        .clicked()
                    {
                        locate = Some(name.to_owned());
                        self.right.focus = diagram::layout(feed).get(&v.id).copied();
                    }
                }
                if feed.incomplete {
                    ui.colored_label(palette.danger, "History incomplete");
                }
                if let Some(name) = locate {
                    self.locate(name);
                }
            } else {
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
            }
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
                    Some(Phase::Verified) => style(palette, Phase::Verified),
                    Some(Phase::Failed) => style(palette, Phase::Failed),
                    Some(Phase::Cancelled) => style(palette, Phase::Cancelled),
                    _ => ("Not verified", palette.muted),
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
                    .desired_width((ui.available_width() - 78.).clamp(60., 158.)),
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
        self.draw_program(ui);
    }
    fn draw_program(&mut self, ui: &mut Ui) {
        let graph = &self.defs.graphs[&self.agent];
        if let Some((index, open)) = self.left.draw(
            ui,
            graph,
            self.replay.as_ref(),
            self.cursor,
            &self.selected,
            self.feed
                .as_ref()
                .and_then(|feed| feed.active().map(|v| feed.name(v.site))),
        ) {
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
    fn locate(&mut self, name: String) {
        if let Some((agent, _)) = name.split_once('.')
            && let Some(site) = self
                .defs
                .graphs
                .get(agent)
                .and_then(|g| g.sites.iter().find(|n| n.name == name))
        {
            self.agent = agent.to_owned();
            self.left.pane.focus = Some(site.pos);
            self.selected = name;
        }
    }
    fn activity(&mut self, ui: &mut Ui) {
        let palette = Palette::of(ui);
        ui.horizontal_wrapped(|ui| {
            ui.heading("Activity");
            if self.replay.is_some() {
                ui.checkbox(&mut self.right.follow, "Follow");
            }
            if let Some(r) = &self.replay {
                let count = r
                    .visible(self.cursor)
                    .filter(|v| v.site == self.selected)
                    .count();
                ui.colored_label(palette.accent, linked_label(count));
                ui.label("·  Synthetic timeline");
            }
        });
        if let Some(feed) = &mut self.feed {
            let linked = feed
                .visits
                .values()
                .filter(|v| feed.name(v.site) == self.selected)
                .count();
            if feed.alias.is_some() {
                ui.label(feed.summary()).on_hover_text("Cumulative through the last settled turn. ? = unknown. Cache reads and writes are included in input.");
            } else {
                ui.label(format!(
                    "{}  ·  Control flow  ·  Purple: child call  ·  Cost unknown",
                    linked_label(linked)
                ));
            }
        }
        self.draw_activity(ui);
    }
    fn draw_activity(&mut self, ui: &mut Ui) {
        if let Some(feed) = &mut self.feed {
            if let Some(name) = diagram::live(ui, &mut self.right, feed, &self.selected) {
                self.locate(name);
            }
        } else if let Some(replay) = &self.replay {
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
                        let dir = if link.from == index { "to" } else { "from" };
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
        let palette = Palette::of(ui);
        ui.horizontal_wrapped(|ui| {
            ui.label(RichText::new(&self.selected).strong().color(palette.accent));
            ui.monospace(format!("rev {}", &self.defs.revision[..12]))
                .on_hover_text(&self.defs.revision);
            if let Some(feed) = &mut self.feed {
                for visit in feed.visits.values() {
                    if feed.name(visit.site) == self.selected
                        && ui
                            .small_button(format!("#{} · {:?}", visit.id, visit.phase))
                            .clicked()
                    {
                        self.right.focus = diagram::layout(feed).get(&visit.id).copied();
                    }
                }
            }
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
                    let (name, color) = style(palette, v.at(self.cursor));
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
        ui.weak("Drag or scroll to pan  ·  Pinch or +/- to zoom  ·  0 resets  ·  Esc exits expanded view  ·  Double-click a composite to open");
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
        let limit = if self.stacked {
            ui.available_height() - 120.
        } else {
            ui.available_width() - 260.
        };
        panel
            .resizable(true)
            .max_size(limit.max(160.))
            .show(ui, |ui| self.program(ui));
        egui::CentralPanel::default().show(ui, |ui| self.activity(ui));
        if self.playing {
            ui.ctx().request_repaint_after(Duration::from_millis(16));
        }
    }
}

struct Desktop {
    browser: Option<browser::Browser>,
    runs: Vec<Scope>,
    current: usize,
}

impl Desktop {
    fn new(feeds: Vec<live::Feed>) -> Self {
        let runs = feeds
            .into_iter()
            .map(|feed| {
                let mut scope = Scope::new(Example::Coder);
                scope.feed = Some(feed);
                scope
            })
            .collect();
        Self {
            runs,
            current: 0,
            browser: None,
        }
    }
    fn examples() -> Self {
        let mut desktop = Self::new(Vec::new());
        desktop.runs.push(Scope::new(Example::Pass));
        desktop
    }
    // Never displace a live observer, even if its alias matches.
    fn slot(&self, alias: u64) -> Option<usize> {
        if let Some((index, feed)) = self
            .runs
            .iter()
            .enumerate()
            .filter_map(|(i, s)| Some((i, s.feed.as_ref()?)))
            .find(|(_, feed)| feed.alias == Some(alias))
        {
            return feed.disconnected.then_some(index);
        }
        if self.runs.len() < 16 {
            return Some(self.runs.len());
        }
        self.runs
            .iter()
            .position(|s| s.feed.as_ref().is_some_and(|f| f.ended))
    }
    fn connect(&mut self, incoming: live::Incoming) {
        let Some(slot) = self.slot(incoming.alias) else {
            return;
        };
        if let Some(feed) = self.runs.get_mut(slot).and_then(|run| run.feed.as_mut())
            && feed.alias == Some(incoming.alias)
            && feed.disconnected
        {
            // Resume in place without changing the current tab or either camera.
            let _ = incoming.resume(feed);
            return;
        }
        let Some(feed) = incoming.start() else {
            return;
        };
        let mut run = Scope::new(Example::Coder);
        run.feed = Some(feed);
        if slot == self.runs.len() {
            self.runs.push(run)
        } else {
            self.runs[slot] = run;
        }
        if let Some(browser) = &mut self.browser {
            browser.reveal();
        }
        self.runs[self.current].left.pane.close();
        self.runs[self.current].right.close();
        self.current = slot;
    }
    fn draw(&mut self, ui: &mut Ui) {
        if let Some(incoming) = self.browser.as_mut().and_then(browser::Browser::incoming) {
            self.connect(incoming);
        }
        for scope in &mut self.runs {
            if let Some(feed) = &mut scope.feed {
                feed.poll();
                if feed.pending() {
                    ui.ctx().request_repaint_after(Duration::from_millis(40));
                }
            }
        }
        let mut scope = self.runs.get_mut(self.current);
        if self.browser.as_mut().is_some_and(|b| b.poll(ui))
            && let Some(scope) = scope.as_deref_mut()
        {
            scope.left.pane.close();
            scope.right.close();
        }
        let expanded = scope
            .as_deref()
            .is_some_and(|s| s.left.pane.expanded() || s.right.expanded());
        let sidebar = self.browser.as_ref().map(|b| b.visible() && !expanded);
        let saved = self
            .browser
            .as_ref()
            .is_some_and(browser::Browser::inspecting);
        let actions = footer::draw(ui, scope.as_deref(), sidebar, saved);
        if let Some(browser) = &mut self.browser {
            if actions.toggle {
                if let Some(scope) = scope.as_deref_mut() {
                    scope.left.pane.close();
                    scope.right.close();
                }
                browser.toggle(expanded || !browser.visible());
                ui.ctx().request_repaint();
            }
            if actions.reconnect
                && let Some(feed) = scope.as_deref_mut().and_then(|s| s.feed.as_mut())
            {
                browser.reconnect();
                feed.retry_since = Some(std::time::Instant::now());
                ui.ctx().request_repaint();
            }
        }
        if let Some(scope) = scope
            && (scope.left.pane.expanded() || scope.right.expanded())
        {
            scope.advance(ui.input(|i| (i.stable_dt * 1000.).round() as u64));
            egui::CentralPanel::default()
                .frame(egui::Frame::NONE)
                .show(ui, |ui| {
                    if scope.left.pane.expanded() {
                        scope.draw_program(ui);
                    } else {
                        scope.draw_activity(ui);
                    }
                });
            if scope.playing {
                ui.ctx().request_repaint_after(Duration::from_millis(16));
            }
            return;
        }
        egui::Panel::top("workspace")
            .frame(
                egui::Frame::NONE
                    .fill(Palette::of(ui).surface)
                    .inner_margin(egui::Margin::symmetric(8, 4)),
            )
            .show(ui, |ui| {
                ui.horizontal(|ui| {
                    ui.heading(RichText::new("Coder Scope").color(Palette::of(ui).accent));
                    if self.browser.is_none() && self.runs.len() > 1 {
                        for i in 0..self.runs.len() {
                            ui.selectable_value(&mut self.current, i, format!("Run {}", i + 1));
                        }
                        ui.weak("Independent feeds   ·   Return is not verification");
                    }
                    ui.with_layout(egui::Layout::right_to_left(egui::Align::Center), |ui| {
                        theme::switch(ui, self.browser.as_ref().map(browser::Browser::home));
                        if !saved
                            && let Some(scope) = self.runs.get_mut(self.current)
                            && theme::pane_layout(ui, scope.stacked)
                        {
                            scope.stacked = !scope.stacked;
                            scope.left.pane.reset();
                            scope.right.reset();
                            ui.ctx().request_repaint();
                        }
                    });
                });
            });
        if let Some(browser) = &mut self.browser {
            browser.draw(ui, &self.runs, &mut self.current);
            if browser.details(ui, !self.runs.is_empty()) {
                return;
            }
        }
        if let Some(scope) = self.runs.get_mut(self.current) {
            ui.push_id(self.current, |ui| scope.show(ui));
        } else {
            egui::CentralPanel::default().show(ui, |ui| {
                ui.vertical_centered(|ui| {
                    ui.add_space((ui.available_height() * 0.42).max(0.));
                    ui.heading("No live session");
                    ui.label("Type /coderscope in a local Sigil chat to watch it here.");
                    ui.weak("Select a saved session in the sidebar to view its details.");
                });
            });
        }
    }
}

impl eframe::App for Desktop {
    fn ui(&mut self, ui: &mut Ui, _frame: &mut eframe::Frame) {
        self.draw(ui);
    }
}

/// Open the offline viewer or watch isolated read-only feeds.
///
/// # Errors
/// Returns native window and graphics initialization errors from eframe.
pub fn run(feeds: Vec<live::Feed>) -> eframe::Result {
    window(if feeds.is_empty() {
        Desktop::examples()
    } else {
        Desktop::new(feeds)
    })
}

/// Launch a desktop browser, or ask the existing window to show Sessions.
///
/// # Errors
/// Returns private directory, window lease or graphics initialization failures.
pub fn standalone() -> Result<(), Box<dyn std::error::Error>> {
    let Some(browser) = browser::Browser::launch()? else {
        return Ok(());
    };
    let mut desktop = Desktop::new(Vec::new());
    desktop.browser = Some(browser);
    window(desktop)?;
    Ok(())
}

fn window(desktop: Desktop) -> eframe::Result {
    let options = eframe::NativeOptions {
        viewport: egui::ViewportBuilder::default()
            .with_inner_size(vec2(1400., 820.))
            .with_min_inner_size(vec2(880., 540.)),
        ..Default::default()
    };
    eframe::run_native(
        "Coder Scope",
        options,
        Box::new(move |cc| {
            theme::install(
                &cc.egui_ctx,
                desktop.browser.as_ref().map(browser::Browser::home),
            );
            Ok(Box::new(desktop))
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
    #[test]
    fn separate_runs_render_their_own_active_visits_and_readers() {
        use coder_observe::stream::State;
        let (mut a, first) = live::channel(10, 128).unwrap();
        let (mut b, second) = live::channel(11, 128).unwrap();
        let mut desktop = Desktop::new(vec![first, second]);
        let ctx = egui::Context::default();
        let paint = |desktop: &mut Desktop| {
            let mut out = ctx.run_ui(
                egui::RawInput {
                    screen_rect: Some(egui::Rect::from_min_size(
                        egui::Pos2::ZERO,
                        vec2(1280., 760.),
                    )),
                    ..Default::default()
                },
                |ui| desktop.draw(ui),
            );
            out.textures_delta.clear();
            assert!(!ctx.tessellate(out.shapes, out.pixels_per_point).is_empty());
        };
        a.record("Coder", "auto", 1, State::Running);
        b.record("Coder", "ask", 1, State::Running);
        paint(&mut desktop);
        desktop.current = 1;
        desktop.runs[0].feed.as_mut().unwrap().paused = true;
        a.record("Coder", "auto", 1, State::Returned);
        b.record("Coder", "ask", 1, State::Failed);
        a.finish();
        b.finish();
        paint(&mut desktop);
        let first = desktop.runs[0].feed.as_ref().unwrap();
        let second = desktop.runs[1].feed.as_ref().unwrap();
        assert_eq!(first.name(first.visits[&1].site), "Coder.auto");
        assert_eq!(first.visits[&1].phase, State::Running);
        assert_eq!(second.name(second.visits[&1].site), "Coder.ask");
        assert_eq!(second.visits[&1].phase, State::Failed);
        desktop.current = 0;
        desktop.runs[0].feed.as_mut().unwrap().paused = false;
        paint(&mut desktop);
        assert_eq!(
            desktop.runs[0].feed.as_ref().unwrap().visits[&1].phase,
            State::Returned
        );
    }
}

#[test]
fn live_slots_reserve_active_sessions_and_reconnect_by_alias() {
    let mut desktop = Desktop::new(vec![]);
    let add = |desktop: &mut Desktop, id| {
        let (_, mut feed) = live::channel(id, 64).unwrap();
        feed.alias = Some(id);
        let mut scope = Scope::new(Example::Coder);
        scope.feed = Some(feed);
        desktop.runs.push(scope);
    };
    let mut observed = vec![desktop.slot(11)];
    add(&mut desktop, 11);
    observed.push(desktop.slot(11));
    observed.push(desktop.slot(12));
    add(&mut desktop, 12);
    desktop.runs[0].feed.as_mut().unwrap().disconnected = true;
    observed.push(desktop.slot(11));
    desktop.runs[0].feed.as_mut().unwrap().disconnected = false;
    for id in 13..=26 {
        add(&mut desktop, id);
    }
    observed.push(desktop.slot(27));
    desktop.runs[4].feed.as_mut().unwrap().ended = true;
    observed.push(desktop.slot(27));
    observed.push(desktop.slot(12));
    let rows: Vec<_> = observed
        .into_iter()
        .enumerate()
        // Model slots are one-based; zero means admission was refused.
        .map(|(i, s)| [i + 1, s.map_or(0, |index| index + 1)])
        .collect();
    assert_eq!(rows[5], [6, 5]);
    if let Some(dir) = std::env::var_os("SCOPE_TEST_RECEIPTS") {
        let file =
            std::fs::File::create_new(std::path::Path::new(&dir).join("scopeHub.json")).unwrap();
        serde_json::to_writer(file, &rows).unwrap();
    }
}
