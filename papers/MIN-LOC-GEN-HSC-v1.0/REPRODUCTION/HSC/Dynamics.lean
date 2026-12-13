/-
  Module 2/6: the B2 synchronous rule on the labelled ring, the departure counter,
  persistence of letters in mixed words, homogeneous orbits, one-step walk lemma.
-/
import HSC.Basic

namespace HSC

open Classical

set_option linter.unusedSectionVars false

variable {α : Type} [DecidableEq α]

abbrev State (α : Type) (n : Nat) := Pos n → α

/-- position `i` fires (leaves its letter) iff its letter is active and the indicated
    neighbour carried the same letter in the OLD state. -/
def firesB {n : Nat} (d : α → Dir) (s : State α n) (i : Pos n) : Bool :=
  match d (s i) with
  | .L => decide (s (prv i) = s i)
  | .R => decide (s (nxt i) = s i)
  | .off => false

/-- synchronous update: a firing position moves to `f` of its letter, others stay. -/
def step {n : Nat} (f : α → α) (d : α → Dir) (s : State α n) : State α n :=
  fun i => if firesB d s i then f (s i) else s i

/-- `run f d s t` = state after `t` transitions. -/
def run {n : Nat} (f : α → α) (d : α → Dir) (s : State α n) : Nat → State α n
  | 0 => s
  | t+1 => step f d (run f d s t)

/-- departures from letter `j` during the transition out of the old state `s`. -/
def Cnt {n : Nat} (d : α → Dir) (s : State α n) (j : α) : Nat :=
  cntN (fun i => if h : i < n + 1 then (decide (s ⟨i, h⟩ = j) && firesB d s ⟨i, h⟩) else false) (n+1)

/-- paper readout `C_j(t)` for transition `t ≥ 1` (old state = `run (t-1)`),
    i.e. `t_paper = t_lean + 1` with `t_lean` the index of the old state. -/
def readout {n : Nat} (f : α → α) (d : α → Dir) (s : State α n) (j : α) (t : Nat) : Nat :=
  Cnt d (run f d s (t - 1)) j

theorem run_succ {n : Nat} (f : α → α) (d : α → Dir) (s : State α n) (t : Nat) :
    run f d s (t+1) = step f d (run f d s t) := rfl

theorem readout_succ {n : Nat} (f : α → α) (d : α → Dir) (s : State α n) (j : α) (t : Nat) :
    readout f d s j (t+1) = Cnt d (run f d s t) j := rfl

theorem Cnt_eq {n : Nat} (d : α → Dir) (s : State α n) (j : α) :
    Cnt d s j = cnt (fun v => s v = j ∧ firesB d s v = true) := by
  unfold Cnt cnt
  apply cntN_congr
  intro i hi
  unfold bp
  simp only [hi, dif_pos]
  by_cases h1 : s ⟨i, hi⟩ = j <;>
    rcases Bool.eq_false_or_eq_true (firesB d s ⟨i, hi⟩) with h2 | h2 <;> simp [h1, h2]

theorem Cnt_pos_iff {n : Nat} (d : α → Dir) (s : State α n) (j : α) :
    0 < Cnt d s j ↔ ∃ v, s v = j ∧ firesB d s v = true := by
  rw [Cnt_eq]
  constructor
  · intro h; exact cnt_pos h
  · intro ⟨v, hv⟩
    have := cnt_inj 1 (fun v => s v = j ∧ firesB d s v = true) (fun _ => v)
      (fun r _ => hv) (fun r r' hr hr' _ => by omega)
    omega

theorem firesB_true {n : Nat} {d : α → Dir} {s : State α n} {i : Pos n} :
    firesB d s i = true ↔
      (d (s i) = .L ∧ s (prv i) = s i) ∨ (d (s i) = .R ∧ s (nxt i) = s i) := by
  unfold firesB
  cases h : d (s i) <;> simp

theorem firesB_false_of {n : Nat} (d : α → Dir) (s : State α n) (i : Pos n)
    (h1 : s (prv i) ≠ s i) (h2 : s (nxt i) ≠ s i) : firesB d s i = false := by
  unfold firesB
  cases d (s i) <;> simp [h1, h2]

theorem firesB_off {n : Nat} (d : α → Dir) (s : State α n) (i : Pos n) (h : d (s i) = .off) :
    firesB d s i = false := by
  unfold firesB; rw [h]

theorem fires_congr {n : Nat} {d1 d2 : α → Dir} {s1 s2 : State α n} {i : Pos n} {b : α}
    (hd : d1 b = d2 b) (h1 : s1 i = b) (h2 : s2 i = b)
    (hp : s1 (prv i) = b ↔ s2 (prv i) = b) (hn : s1 (nxt i) = b ↔ s2 (nxt i) = b) :
    firesB d1 s1 i = firesB d2 s2 i := by
  unfold firesB
  rw [h1, h2, hd]
  cases d2 b
  · simp only [decide_eq_decide]; exact hp
  · simp only [decide_eq_decide]; exact hn
  · rfl

theorem step_fire {n : Nat} {f : α → α} {d : α → Dir} {s : State α n} {i : Pos n}
    (h : firesB d s i = true) : step f d s i = f (s i) := by
  unfold step; simp [h]

theorem step_nofire {n : Nat} {f : α → α} {d : α → Dir} {s : State α n} {i : Pos n}
    (h : firesB d s i = false) : step f d s i = s i := by
  unfold step; simp [h]

theorem fires_pair {n : Nat} {d : α → Dir} {s : State α n} {i : Pos n} (hn : 1 ≤ n)
    (h : firesB d s i = true) : ∃ w, w ≠ i ∧ s w = s i := by
  rcases firesB_true.mp h with ⟨_, hp⟩ | ⟨_, hp⟩
  · exact ⟨prv i, prv_ne hn i, hp⟩
  · exact ⟨nxt i, nxt_ne hn i, hp⟩

/-! ## Presence, mixed words, persistence -/

def Present {n : Nat} (s : State α n) (j : α) : Prop := ∃ v, s v = j

def Mixed {n : Nat} (s : State α n) : Prop := ∃ u v, s u ≠ s v

theorem mixed_n {n : Nat} {s : State α n} (h : Mixed s) : 1 ≤ n := by
  obtain ⟨u, v, huv⟩ := h
  refine Classical.byContradiction fun hn => ?_
  have : u = v := by apply Fin.ext; have := u.isLt; have := v.isLt; omega
  exact huv (this ▸ rfl)

/-- a letter present in a mixed word survives one synchronous transition -/
theorem persist {n : Nat} (f : α → α) (d : α → Dir) {s : State α n} (hm : Mixed s) {j : α}
    (hj : Present s j) : Present (step f d s) j := by
  obtain ⟨v, hv⟩ := hj
  refine Classical.byContradiction fun hno => ?_
  -- every j-position fires
  have hall : ∀ u, s u = j → firesB d s u = true := by
    intro u hu
    cases hf : firesB d s u
    · exact absurd ⟨u, by rw [step_nofire hf, hu]⟩ hno
    · rfl
  obtain ⟨u0, v0, hne⟩ := hm
  have hconst : ∀ u, s u = j := by
    cases hdj : d j with
    | off =>
      have := hall v hv
      rw [firesB_off d s v (by rw [hv]; exact hdj)] at this
      exact absurd this (by simp)
    | L =>
      apply all_of_prv_closed (fun u => s u = j) v hv
      intro u hu
      rcases firesB_true.mp (hall u hu) with ⟨_, hp⟩ | ⟨hR, _⟩
      · rw [hp, hu]
      · rw [hu, hdj] at hR; exact absurd hR (by simp)
    | R =>
      apply all_of_nxt_closed (fun u => s u = j) v hv
      intro u hu
      rcases firesB_true.mp (hall u hu) with ⟨hL, _⟩ | ⟨_, hp⟩
      · rw [hu, hdj] at hL; exact absurd hL (by simp)
      · rw [hp, hu]
  exact hne (by rw [hconst u0, hconst v0])

theorem mixed_step {n : Nat} (f : α → α) (d : α → Dir) {s : State α n} (hm : Mixed s) :
    Mixed (step f d s) := by
  obtain ⟨u, v, huv⟩ := hm
  obtain ⟨u', hu'⟩ := persist f d ⟨u, v, huv⟩ ⟨u, rfl⟩
  obtain ⟨v', hv'⟩ := persist f d ⟨u, v, huv⟩ ⟨v, rfl⟩
  exact ⟨u', v', by rw [hu', hv']; exact huv⟩

theorem run_mixed {n : Nat} (f : α → α) (d : α → Dir) {s : State α n} (hm : Mixed s) :
    ∀ t, Mixed (run f d s t) := by
  intro t
  induction t with
  | zero => exact hm
  | succ t ih => exact mixed_step f d ih

theorem present_mono {n : Nat} (f : α → α) (d : α → Dir) {s : State α n} (hm : Mixed s) {j : α}
    {t : Nat} (h : Present (run f d s t) j) : ∀ t', t ≤ t' → Present (run f d s t') j := by
  intro t' ht
  induction t' with
  | zero => have : t = 0 := by omega
            subst this; exact h
  | succ t' ih =>
    by_cases e : t = t' + 1
    · subst e; exact h
    · exact persist f d (run_mixed f d hm t') (ih (by omega))

theorem absent_before {n : Nat} (f : α → α) (d : α → Dir) {s : State α n} (hm : Mixed s) {j : α}
    {t : Nat} (h : ¬ Present (run f d s t) j) : ∀ e, e ≤ t → ¬ Present (run f d s e) j :=
  fun e he hp => h (present_mono f d hm hp t he)

theorem present_of_Cnt {n : Nat} {d : α → Dir} {s : State α n} {j : α} (h : 0 < Cnt d s j) :
    Present s j := by
  obtain ⟨v, hv, _⟩ := (Cnt_pos_iff d s j).mp h
  exact ⟨v, hv⟩

/-! ## Masks differing only at `a` -/

/-- two masks that agree off `a` and agree on whether `a` is active
    (the L/R contrast is the instance `d1 a = L`, `d2 a = R`). -/
structure Contrast (d1 d2 : α → Dir) (a : α) : Prop where
  same : ∀ j, j ≠ a → d1 j = d2 j
  act : d1 a = .off ↔ d2 a = .off

theorem Contrast.symm {d1 d2 : α → Dir} {a : α} (h : Contrast d1 d2 a) : Contrast d2 d1 a :=
  ⟨fun j hj => (h.same j hj).symm, h.act.symm⟩

theorem Contrast.active {d1 d2 : α → Dir} {a : α} (h : Contrast d1 d2 a) (j : α) :
    d1 j = .off ↔ d2 j = .off := by
  by_cases e : j = a
  · subst e; exact h.act
  · rw [h.same j e]

/-! ## Homogeneous seeds: identical orbits under any contrast -/

def Const {n : Nat} (s : State α n) : Prop := ∀ u v, s u = s v

theorem fires_const {n : Nat} (d : α → Dir) {s : State α n} (hc : Const s) (i : Pos n) :
    firesB d s i = (match d (s i) with | .off => false | _ => true) := by
  unfold firesB
  cases d (s i) <;> simp [hc (prv i) i, hc (nxt i) i]

theorem homogeneous_orbits {n : Nat} (f : α → α) {d1 d2 : α → Dir} {a : α} (hC : Contrast d1 d2 a)
    {s : State α n} (hc : Const s) : ∀ t, run f d1 s t = run f d2 s t ∧ Const (run f d1 s t) := by
  intro t
  induction t with
  | zero => exact ⟨rfl, hc⟩
  | succ t ih =>
    obtain ⟨heq, hct⟩ := ih
    have hfire : ∀ i, firesB d1 (run f d1 s t) i = firesB d2 (run f d2 s t) i := by
      intro i
      rw [← heq, fires_const d1 hct, fires_const d2 hct]
      have := hC.active (run f d1 s t i)
      cases h1 : d1 (run f d1 s t i) <;> cases h2 : d2 (run f d1 s t i) <;> simp_all
    refine ⟨?_, ?_⟩
    · funext i
      show step f d1 (run f d1 s t) i = step f d2 (run f d2 s t) i
      unfold step; rw [hfire i, ← heq]
    · intro u v
      show step f d1 (run f d1 s t) u = step f d1 (run f d1 s t) v
      unfold step
      rw [fires_const d1 hct u, fires_const d1 hct v, hct u v]

theorem homogeneous_blind {n : Nat} (f : α → α) {d1 d2 : α → Dir} {a : α} (hC : Contrast d1 d2 a)
    {s : State α n} (hc : Const s) (c : α) (t : Nat) :
    Cnt d1 (run f d1 s t) c = Cnt d2 (run f d2 s t) c := by
  obtain ⟨heq, hct⟩ := homogeneous_orbits f hC hc t
  rw [Cnt_eq, Cnt_eq, ← heq]
  apply cnt_congr
  intro v
  rw [fires_const d1 hct, fires_const d2 hct]
  have := hC.active (run f d1 s t v)
  cases h1 : d1 (run f d1 s t v) <;> cases h2 : d2 (run f d1 s t v) <;> simp_all

theorem not_const_mixed {n : Nat} {s : State α n} (h : ¬ Const s) : Mixed s := by
  refine Classical.byContradiction fun hm => h ?_
  intro u v
  refine Classical.byContradiction fun e => hm ⟨u, v, e⟩

/-! ## One-step backward walk of positive departures (P0B §1.2) -/

/-- a positive departure from `j` after a transition has a positive departure of some
    predecessor `b` (`f b = j`) in the previous transition, in the SAME orbit. -/
theorem walk_step {n : Nat} (f : α → α) (d : α → Dir) (s : State α n) (j : α)
    (h : 0 < Cnt d (step f d s) j) : ∃ b, f b = j ∧ 0 < Cnt d s b := by
  obtain ⟨v, hv, hf⟩ := (Cnt_pos_iff d _ j).mp h
  -- the indicated neighbour of v also carries j in the new state
  have hnb : ∃ w, step f d s w = j ∧
      ((d j = .L ∧ w = prv v) ∨ (d j = .R ∧ w = nxt v)) := by
    rcases firesB_true.mp hf with ⟨hL, hp⟩ | ⟨hR, hp⟩
    · exact ⟨prv v, by rw [hp, hv], Or.inl ⟨by rw [← hv]; exact hL, rfl⟩⟩
    · exact ⟨nxt v, by rw [hp, hv], Or.inr ⟨by rw [← hv]; exact hR, rfl⟩⟩
  obtain ⟨w, hw, hdir⟩ := hnb
  -- if either v or w got j by firing, we found a predecessor
  by_cases fv : firesB d s v = true
  · refine ⟨s v, ?_, (Cnt_pos_iff d s _).mpr ⟨v, rfl, fv⟩⟩
    rw [← step_fire (f := f) fv]; exact hv
  by_cases fw : firesB d s w = true
  · refine ⟨s w, ?_, (Cnt_pos_iff d s _).mpr ⟨w, rfl, fw⟩⟩
    rw [← step_fire (f := f) fw]; exact hw
  -- otherwise both kept j, and then v would have fired: contradiction
  have fv' : firesB d s v = false := by cases h : firesB d s v <;> simp_all
  have fw' : firesB d s w = false := by cases h : firesB d s w <;> simp_all
  have sv : s v = j := by rw [← step_nofire (f := f) fv']; exact hv
  have sw : s w = j := by rw [← step_nofire (f := f) fw']; exact hw
  have : firesB d s v = true := by
    rcases hdir with ⟨hL, e⟩ | ⟨hR, e⟩
    · subst e; exact firesB_true.mpr (Or.inl ⟨by rw [sv]; exact hL, by rw [sw, sv]⟩)
    · subst e; exact firesB_true.mpr (Or.inr ⟨by rw [sv]; exact hR, by rw [sw, sv]⟩)
  rw [fv'] at this; exact absurd this (by simp)

/-- iterated backward walk: a positive departure from `c` at old-state index `t`
    gives letters `iter f r b0` (`r ≤ m`) each departing positively at index `t-m+r`. -/
theorem walk_iter {n : Nat} (f : α → α) (d : α → Dir) (s : State α n) (c : α) (t : Nat)
    (h : 0 < Cnt d (run f d s t) c) :
    ∀ m, m ≤ t → ∃ b0, iter f m b0 = c ∧ ∀ r, r ≤ m → 0 < Cnt d (run f d s (t - m + r)) (iter f r b0) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨c, rfl, fun r hr => by
              have : r = 0 := by omega
              subst this; simpa [iter_zero] using h⟩
  | succ m ih =>
    intro hm
    obtain ⟨b0, hb0, hpos⟩ := ih (by omega)
    have h0 := hpos 0 (by omega)
    simp only [iter_zero, Nat.add_zero] at h0
    have ht : t - m = (t - (m+1)) + 1 := by omega
    rw [ht, run_succ] at h0
    obtain ⟨b', hb', hpos'⟩ := walk_step f d _ b0 h0
    refine ⟨b', ?_, ?_⟩
    · rw [iter_succ', hb', hb0]
    · intro r hr
      cases r with
      | zero => simpa [iter_zero] using hpos'
      | succ r =>
        rw [iter_succ', hb']
        have := hpos r (by omega)
        have e : t - (m+1) + (r+1) = t - m + r := by omega
        rw [e]; exact this

end HSC
