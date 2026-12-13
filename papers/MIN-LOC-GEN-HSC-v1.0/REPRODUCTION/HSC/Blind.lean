/-
  Module 4/6: isolation (L1), presence of `a` (L2(i)), causal bound, transport/cut lemma
  (replaces the first-difference ordering L3), ancestor-class facts (L6: no entry, retention,
  origin of a pair), the capacity induction `B(i) ⇒ w(i) ≥ i+2` (P2/03 §2), and the
  all-time blindness of H-SC (P2/03 §3), all derived from the dynamics.
-/
import HSC.Orbit

namespace HSC

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {α : Type} [DecidableEq α]

/-! ## Generic agreement / transport -/

section Transport

variable {n : Nat}

/-- two states agree at every position where either of them carries a letter of `D` -/
def AgreeOn (D : α → Prop) (s1 s2 : State α n) : Prop :=
  ∀ w, (D (s1 w) ∨ D (s2 w)) → s1 w = s2 w

/-- departure sets of letter `b` coincide (position by position) -/
def DepAgree (d1 d2 : α → Dir) (s1 s2 : State α n) (b : α) : Prop :=
  ∀ w, (s1 w = b ∧ firesB d1 s1 w = true) ↔ (s2 w = b ∧ firesB d2 s2 w = true)

theorem AgreeOn.symm {D : α → Prop} {s1 s2 : State α n} (h : AgreeOn D s1 s2) : AgreeOn D s2 s1 :=
  fun w hw => (h w hw.symm).symm

theorem DepAgree.symm {d1 d2 : α → Dir} {s1 s2 : State α n} {b : α} (h : DepAgree d1 d2 s1 s2 b) :
    DepAgree d2 d1 s2 s1 b := fun w => (h w).symm

theorem fires_agree {D : α → Prop} {d1 d2 : α → Dir} {s1 s2 : State α n} (hA : AgreeOn D s1 s2)
    {b : α} (hD : D b) (hd : d1 b = d2 b) {w : Pos n} (h1 : s1 w = b) (h2 : s2 w = b) :
    firesB d1 s1 w = firesB d2 s2 w := by
  apply fires_congr hd h1 h2
  · constructor
    · intro h; rw [← hA _ (Or.inl (h ▸ hD))]; exact h
    · intro h; rw [hA _ (Or.inr (h ▸ hD))]; exact h
  · constructor
    · intro h; rw [← hA _ (Or.inl (h ▸ hD))]; exact h
    · intro h; rw [hA _ (Or.inr (h ▸ hD))]; exact h

theorem depAgree_of_agree {D : α → Prop} {d1 d2 : α → Dir} {s1 s2 : State α n}
    (hA : AgreeOn D s1 s2) {b : α} (hD : D b) (hd : d1 b = d2 b) : DepAgree d1 d2 s1 s2 b := by
  intro w
  constructor
  · intro ⟨h1, hf⟩
    have h2 : s2 w = b := by rw [← hA w (Or.inl (h1 ▸ hD))]; exact h1
    exact ⟨h2, by rw [← fires_agree hA hD hd h1 h2]; exact hf⟩
  · intro ⟨h2, hf⟩
    have h1 : s1 w = b := by rw [hA w (Or.inr (h2 ▸ hD))]; exact h2
    exact ⟨h1, by rw [fires_agree hA hD hd h1 h2]; exact hf⟩

theorem cnt_eq_of_agree {D : α → Prop} {d1 d2 : α → Dir} {s1 s2 : State α n}
    (hA : AgreeOn D s1 s2) {c : α} (hD : D c) (hd : d1 c = d2 c) : Cnt d1 s1 c = Cnt d2 s2 c := by
  rw [Cnt_eq, Cnt_eq]
  exact cnt_congr _ _ (depAgree_of_agree hA hD hd)

theorem step_cases (f : α → α) (d : α → Dir) (s : State α n) (w : Pos n) :
    step f d s w = s w ∨ (firesB d s w = true ∧ step f d s w = f (s w)) := by
  cases h : firesB d s w
  · left; exact step_nofire h
  · right; exact ⟨rfl, step_fire h⟩

/-- one transport step, one orientation -/
theorem transport_step_one (f : α → α) {d1 d2 : α → Dir} {a : α} {D : α → Prop}
    (hDa : ¬ D a) (hsame : ∀ j, j ≠ a → d1 j = d2 j) {s1 s2 : State α n} (hA : AgreeOn D s1 s2)
    (hin : ∀ b, ¬ D b → D (f b) → DepAgree d1 d2 s1 s2 b) (w : Pos n)
    (hw : D (step f d1 s1 w)) : step f d1 s1 w = step f d2 s2 w := by
  by_cases hb : D (s1 w)
  · have h2 : s2 w = s1 w := (hA w (Or.inl hb)).symm
    have hna : s1 w ≠ a := fun e => hDa (e ▸ hb)
    have hf := fires_agree hA hb (hsame _ hna) rfl h2
    unfold step; rw [hf, h2]
  · rcases step_cases f d1 s1 w with e | ⟨hf, e⟩
    · rw [e] at hw; exact absurd hw hb
    · rw [e] at hw
      obtain ⟨h2, hf2⟩ := (hin (s1 w) hb hw w).mp ⟨rfl, hf⟩
      rw [e, step_fire hf2, h2]

theorem transport_step (f : α → α) {d1 d2 : α → Dir} {a : α} {D : α → Prop}
    (hDa : ¬ D a) (hsame : ∀ j, j ≠ a → d1 j = d2 j) {s1 s2 : State α n} (hA : AgreeOn D s1 s2)
    (hin : ∀ b, ¬ D b → D (f b) → DepAgree d1 d2 s1 s2 b) :
    AgreeOn D (step f d1 s1) (step f d2 s2) := by
  intro w hw
  rcases hw with hw | hw
  · exact transport_step_one f hDa hsame hA hin w hw
  · exact (transport_step_one f hDa (fun j hj => (hsame j hj).symm) hA.symm
      (fun b h1 h2 => (hin b h1 h2).symm) w hw).symm

/-- transport: if departures into `D` from outside agree at all earlier times, the two
    orbits agree on `D`-positions now. -/
theorem transport (f : α → α) {d1 d2 : α → Dir} {a : α} {D : α → Prop}
    (hDa : ¬ D a) (hsame : ∀ j, j ≠ a → d1 j = d2 j) (s : State α n) :
    ∀ t, (∀ e, e < t → ∀ b, ¬ D b → D (f b) → DepAgree d1 d2 (run f d1 s e) (run f d2 s e) b) →
      AgreeOn D (run f d1 s t) (run f d2 s t) := by
  intro t
  induction t with
  | zero => intro _ w _; rfl
  | succ t ih =>
    intro hin
    exact transport_step f hDa hsame (ih (fun e he => hin e (by omega))) (hin t (by omega))

end Transport

/-! ## Facts in a fixed orbit structure -/

section Main

variable {n : Nat} {f : α → α} {a : α} {τ L : Nat}

/-- L1: letters outside `fwd(a)` are carried identically in both orbits, for all time. -/
theorem iso (O : OrbitCert f a τ L) {d1 d2 : α → Dir} (hC : Contrast d1 d2 a) (s : State α n)
    (t : Nat) : AgreeOn (fun b => ¬ InFwd f a b) (run f d1 s t) (run f d2 s t) := by
  apply transport f (a := a) (by intro h; exact h (fwd_A 0)) hC.same s t
  intro e _ b hb hfb
  exact absurd (fwd_f (Classical.byContradiction hb)) hfb

theorem iso_dep (O : OrbitCert f a τ L) {d1 d2 : α → Dir} (hC : Contrast d1 d2 a) (s : State α n)
    (t : Nat) {b : α} (hb : ¬ InFwd f a b) :
    DepAgree d1 d2 (run f d1 s t) (run f d2 s t) b := by
  apply depAgree_of_agree (iso O hC s t) hb
  apply hC.same
  intro e; exact hb (e ▸ fwd_A 0)

/-- L2(i): `a` is present in one orbit iff in the other (mixed seed). -/
theorem l2 (O : OrbitCert f a τ L) {d1 d2 : α → Dir} (hC : Contrast d1 d2 a) {s : State α n}
    (hm : Mixed s) : ∀ t, Present (run f d1 s t) a ↔ Present (run f d2 s t) a := by
  have one : ∀ {e1 e2 : α → Dir}, Contrast e1 e2 a → ∀ t,
      (Present (run f e1 s t) a ↔ Present (run f e2 s t) a) →
      Present (run f e1 s (t+1)) a → Present (run f e2 s (t+1)) a := by
    intro e1 e2 hC' t ih hp
    by_cases h : Present (run f e1 s t) a
    · exact persist f e2 (run_mixed f e2 hm t) (ih.mp h)
    · obtain ⟨w, hw⟩ := hp
      rcases step_cases f e1 (run f e1 s t) w with e | ⟨hf, e⟩
      · exact absurd ⟨w, by rw [← e]; exact hw⟩ h
      · have hb : ¬ InFwd f a (run f e1 s t w) := by
          intro hfwd; exact O.pred_a hfwd (by rw [← e]; exact hw)
        obtain ⟨h2, hf2⟩ := (iso_dep O hC' s t hb w).mp ⟨rfl, hf⟩
        refine ⟨w, ?_⟩
        show step f e2 (run f e2 s t) w = a
        rw [step_fire hf2, h2, ← e]; exact hw
  intro t
  induction t with
  | zero => exact Iff.rfl
  | succ t ih => exact ⟨one hC t ih, one hC.symm t ih.symm⟩

/-- causal lemma: at state index `e`, positions where the orbits differ carry letters
    among `a_0 … a_e` in both orbits. -/
theorem causal_diff {d1 d2 : α → Dir} (hC : Contrast d1 d2 a) (s : State α n) :
    ∀ e w, run f d1 s e w ≠ run f d2 s e w →
      (∃ j, j ≤ e ∧ iter f j a = run f d1 s e w) ∧ (∃ j, j ≤ e ∧ iter f j a = run f d2 s e w) := by
  have up : ∀ e b, (∃ j, j ≤ e ∧ iter f j a = b) →
      (∃ j, j ≤ e + 1 ∧ iter f j a = b) ∧ (∃ j, j ≤ e + 1 ∧ iter f j a = f b) := by
    intro e b ⟨j, hj, hb⟩
    exact ⟨⟨j, by omega, hb⟩, ⟨j+1, by omega, by rw [iter_succ, hb]⟩⟩
  have res : ∀ e (s' : State α n) (d : α → Dir) w b, (∃ j, j ≤ e ∧ iter f j a = b) → s' w = b →
      ∃ j, j ≤ e + 1 ∧ iter f j a = step f d s' w := by
    intro e s' d w b hb hw
    rcases step_cases f d s' w with h | ⟨_, h⟩
    · rw [h, hw]; exact (up e b hb).1
    · rw [h, hw]; exact (up e b hb).2
  intro e
  induction e with
  | zero => intro w h; exact absurd rfl h
  | succ e ih =>
    intro w hne
    show (∃ j, j ≤ e + 1 ∧ iter f j a = step f d1 (run f d1 s e) w) ∧
      (∃ j, j ≤ e + 1 ∧ iter f j a = step f d2 (run f d2 s e) w)
    by_cases heq : run f d1 s e w = run f d2 s e w
    · -- same letter b, different firing
      have hb : ∃ j, j ≤ e ∧ iter f j a = run f d1 s e w := by
        by_cases hba : run f d1 s e w = a
        · exact ⟨0, by omega, hba.symm⟩
        · refine Classical.byContradiction fun hno => ?_
          apply hne
          show step f d1 (run f d1 s e) w = step f d2 (run f d2 s e) w
          have hf : firesB d1 (run f d1 s e) w = firesB d2 (run f d2 s e) w := by
            apply fires_congr (hC.same _ hba) rfl heq.symm
            · constructor
              · intro h
                refine Classical.byContradiction fun h2 => ?_
                have := (ih (prv w) (by rw [h]; exact fun e' => h2 e'.symm)).1
                exact hno (h ▸ this)
              · intro h
                refine Classical.byContradiction fun h2 => ?_
                have := (ih (prv w) (fun e' => h2 (e'.trans h))).2
                rw [h] at this; exact hno this
            · constructor
              · intro h
                refine Classical.byContradiction fun h2 => ?_
                have := (ih (nxt w) (by rw [h]; exact fun e' => h2 e'.symm)).1
                exact hno (h ▸ this)
              · intro h
                refine Classical.byContradiction fun h2 => ?_
                have := (ih (nxt w) (fun e' => h2 (e'.trans h))).2
                rw [h] at this; exact hno this
          unfold step; rw [hf, heq]
      exact ⟨res e _ d1 w _ hb rfl, res e _ d2 w _ (heq ▸ hb) rfl⟩
    · obtain ⟨h1, h2⟩ := ih w heq
      exact ⟨res e _ d1 w _ h1 rfl, res e _ d2 w _ h2 rfl⟩

/-- causal bound for the counter (any scale, any seed): before state index `k` the
    readouts of `c = a_k` coincide. -/
theorem causal_cnt (O : OrbitCert f a τ L) {k : Nat} (hk : k < τ + L) {d1 d2 : α → Dir}
    (hC : Contrast d1 d2 a) (s : State α n) (e : Nat) (he : e < k) :
    Cnt d1 (run f d1 s e) (iter f k a) = Cnt d2 (run f d2 s e) (iter f k a) := by
  let P : α → Prop := fun b => ∃ j, j ≤ e ∧ iter f j a = b
  have hA : AgreeOn (fun b => ¬ P b) (run f d1 s e) (run f d2 s e) := by
    intro w hw
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨h1, h2⟩ := causal_diff hC s e w hne
    rcases hw with hw | hw
    · exact hw h1
    · exact hw h2
  apply cnt_eq_of_agree hA
  · intro ⟨j, hj, hjk⟩
    have := O.distinct j k (by omega) hk hjk
    omega
  · apply hC.same
    intro hka
    have := O.tail_unique k 0 O.tau1 (by rw [hka]; rfl)
    omega

/-- ancestor classes: no position ever enters `U_m` -/
theorem no_entry (d : α → Dir) (s : State α n) (m : Nat) :
    ∀ e w, U f a m (run f d s e w) → U f a m (s w) := by
  intro e
  induction e with
  | zero => intro w h; exact h
  | succ e ih =>
    intro w h
    apply ih w
    rcases step_cases f d (run f d s e) w with h' | ⟨_, h'⟩
    · show U f a m (run f d s e w); rw [← h']; exact h
    · apply U_pred; rw [← h']; exact h

/-- L6 retention: if `a_{m+1}` is absent at time `e0` (mixed seed), every position whose seed
    letter is in `U_m` still carries a letter of `U_m` at every time `≤ e0`. -/
theorem retention (O : OrbitCert f a τ L) (d : α → Dir) {s : State α n} (hm : Mixed s) {m : Nat}
    (hm' : m < τ) {e0 : Nat} (habs : ¬ Present (run f d s e0) (iter f (m+1) a)) :
    ∀ e, e ≤ e0 → ∀ w, U f a m (s w) → U f a m (run f d s e w) := by
  intro e
  induction e with
  | zero => intro _ w h; exact h
  | succ e ih =>
    intro he w hw
    have hb := ih (by omega) w hw
    rcases step_cases f d (run f d s e) w with h' | ⟨_, h'⟩
    · show U f a m (step f d (run f d s e) w); rw [h']; exact hb
    · show U f a m (step f d (run f d s e) w)
      rw [h']
      refine Classical.byContradiction fun hno => ?_
      have hbm := U_exit hb hno
      apply habs
      apply present_mono f d hm (t := e + 1) _ e0 he
      exact ⟨w, by show step f d (run f d s e) w = _; rw [h', hbm]; rfl⟩

/-- origin of a tail letter: if `a_i` (1 ≤ i < τ) never occurs in orbit 1 up to `e0`, every
    position of orbit 2 carrying a letter of `U_i ∩ fwd(a)` at a time `≤ e0` has its seed
    letter in `U_{i-1}`. -/
theorem origin (O : OrbitCert f a τ L) {d1 d2 : α → Dir} (hC : Contrast d1 d2 a) (s : State α n)
    {i : Nat} (hi1 : 1 ≤ i) (hi : i < τ) {e0 : Nat}
    (hu : ∀ e, e ≤ e0 → ¬ Present (run f d1 s e) (iter f i a)) :
    ∀ e, e ≤ e0 → ∀ w, U f a i (run f d2 s e w) → InFwd f a (run f d2 s e w) →
      U f a (i-1) (s w) := by
  intro e
  induction e with
  | zero =>
    intro _ w h1 h2
    obtain ⟨l, hl, hb⟩ := O.U_fwd hi h1 h2
    by_cases hli : l = i
    · subst hli; exact absurd ⟨w, hb⟩ (hu 0 (by omega))
    · show U f a (i-1) (run f d2 s 0 w); rw [hb]; exact (O.U_A (by omega) l).mpr (by omega)
  | succ e ih =>
    intro he w h1 h2
    have hstep : run f d2 s (e+1) w = step f d2 (run f d2 s e) w := rfl
    by_cases hf : InFwd f a (run f d2 s e w)
    · apply ih (by omega) w _ hf
      rcases step_cases f d2 (run f d2 s e) w with h' | ⟨_, h'⟩
      · rw [← h', ← hstep]; exact h1
      · apply U_pred; rw [← h', ← hstep]; exact h1
    · rcases step_cases f d2 (run f d2 s e) w with h' | ⟨hfi, h'⟩
      · rw [hstep, h'] at h2; exact absurd h2 hf
      · rw [hstep, h'] at h1 h2
        obtain ⟨l, hl, hb⟩ := O.U_fwd hi h1 h2
        by_cases hli : l = i
        · subst hli
          obtain ⟨hu1, hf1⟩ := (iso_dep O hC s e hf w).mpr ⟨rfl, hfi⟩
          apply absurd _ (hu (e+1) he)
          refine ⟨w, ?_⟩
          show step f d1 (run f d1 s e) w = _
          rw [step_fire hf1, hu1, hb]
        · apply no_entry d2 s (i-1) (e+1) w
          rw [hstep, h', hb]; exact (O.U_A (by omega) l).mpr (by omega)

/-- the cut lemma (replacing the ordering L3): if the orbits disagree on a `D_p`-position at
    time `t`, then at some earlier time the departure sets of `a_p` differ. -/
theorem cut (O : OrbitCert f a τ L) {d1 d2 : α → Dir} (hC : Contrast d1 d2 a) (s : State α n)
    {p : Nat} (hp : p < τ) {t : Nat} (hdis : ¬ AgreeOn (Dn f a p) (run f d1 s t) (run f d2 s t)) :
    ∃ e, e < t ∧ ¬ DepAgree d1 d2 (run f d1 s e) (run f d2 s e) (iter f p a) := by
  refine Classical.byContradiction fun hno => hdis ?_
  apply transport f (O.a_notin_Dn p) hC.same s t
  intro e he b h1 h2
  rcases O.Dn_inflow hp h1 h2 with hb | hb
  · exact iso_dep O hC s e hb
  · rw [hb]
    exact Classical.byContradiction fun h => hno ⟨e, he, h⟩

theorem pair_of_dep {d1 d2 : α → Dir} {s1 s2 : State α n} {b : α} (h : ¬ DepAgree d1 d2 s1 s2 b)
    (h2 : ¬ Present s2 b) : ∃ w, s1 w = b ∧ firesB d1 s1 w = true := by
  refine Classical.byContradiction fun hno => h ?_
  intro w
  constructor
  · intro hw; exact absurd ⟨w, hw⟩ hno
  · intro ⟨hw, _⟩; exact absurd ⟨w, hw⟩ h2

/-- counting `m` distinct letters present in a state, one of them on two positions -/
theorem cnt_letters (s : State α n) (P : Pos n → Prop) (h : Nat → α) (m r0 : Nat) (hr0 : r0 < m)
    (hinj : ∀ r r', r < m → r' < m → h r = h r' → r = r')
    (hex : ∀ r, r < m → ∃ w, s w = h r ∧ P w) {w1 w2 : Pos n} (hne : w1 ≠ w2)
    (h1 : s w1 = h r0) (h2 : s w2 = h r0) (hp1 : P w1) (hp2 : P w2) : m + 1 ≤ cnt P := by
  let g0 : Nat → Pos n := fun r => if hr : r < m then Classical.choose (hex r hr) else w1
  have g0s : ∀ r (hr : r < m), s (g0 r) = h r ∧ P (g0 r) := by
    intro r hr; simp only [g0, hr, dif_pos]; exact Classical.choose_spec (hex r hr)
  let g : Nat → Pos n := fun r => if r = r0 then w1 else if r = m then w2 else g0 r
  have gs : ∀ r, r < m → s (g r) = h r := by
    intro r hr
    by_cases e : r = r0
    · simp only [g, e, if_true]; exact h1
    · simp only [g, e, if_false, show r ≠ m by omega]; exact (g0s r hr).1
  have gm : g m = w2 := by simp [g, show m ≠ r0 by omega]
  apply cnt_inj (m+1) P g
  · intro r hr
    by_cases e : r = r0
    · simp only [g, e, if_true]; exact hp1
    · by_cases e2 : r = m
      · rw [e2, gm]; exact hp2
      · simp only [g, e, e2, if_false]; exact (g0s r (by omega)).2
  · intro r r' hr hr' e
    by_cases a1 : r = m <;> by_cases a2 : r' = m
    · omega
    · -- g m = w2 = g r', r' < m
      rw [a1, gm] at e
      have := gs r' (by omega)
      rw [← e, h2] at this
      have hrr := hinj r0 r' hr0 (by omega) this
      subst hrr
      simp [g] at e
      exact absurd e.symm hne
    · rw [a2, gm] at e
      have := gs r (by omega)
      rw [e, h2] at this
      have hrr := hinj r0 r hr0 (by omega) this
      subst hrr
      simp [g] at e
      exact absurd e hne
    · have e1 := gs r (by omega)
      have e2 := gs r' (by omega)
      rw [e] at e1
      exact hinj r r' (by omega) (by omega) (e1.symm.trans e2)

/-- seed positions of the ancestor class of `a_{i-1}`: `w(i) = |W(i)|` -/
noncomputable def wcap (f : α → α) (a : α) (s : State α n) (i : Nat) : Nat :=
  cnt (fun w => U f a (i-1) (s w))

/-- P2/03 §2: `B(i) ⇒ w(i) ≥ i+2`, by strong induction, for any ordering of the two orbits. -/
theorem B_bound (O : OrbitCert f a τ L) {s : State α n} (hm : Mixed s) :
    ∀ i, 1 ≤ i → i < τ → ∀ (d1 d2 : α → Dir), Contrast d1 d2 a → ∀ e,
      ¬ Present (run f d1 s e) (iter f i a) →
      (∃ w1 w2, w1 ≠ w2 ∧ run f d2 s e w1 = iter f i a ∧ run f d2 s e w2 = iter f i a) →
      i + 2 ≤ wcap f a s i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi1 hi d1 d2 hC e hu ⟨w1, w2, hne, hw1, hw2⟩
    have hu' := absent_before f d1 hm hu
    have horig := origin O hC s hi1 hi hu'
    have hW1 : U f a (i-1) (s w1) :=
      horig e (Nat.le_refl _) w1 (by rw [hw1]; exact U_self i) (by rw [hw1]; exact fwd_A i)
    have hW2 : U f a (i-1) (s w2) :=
      horig e (Nat.le_refl _) w2 (by rw [hw2]; exact U_self i) (by rw [hw2]; exact fwd_A i)
    by_cases hall : ∀ r, r < i → Present (run f d2 s e) (iter f r a)
    · -- direct case: a_0 … a_{i-1} and the pair of a_i, all in W(i)
      have := cnt_letters (run f d2 s e) (fun w => U f a (i-1) (s w)) (fun r => iter f r a)
        (i+1) i (by omega)
        (fun r r' hr hr' h => O.distinct r r' (by omega) (by omega) h)
        (by
          intro r hr
          by_cases hri : r = i
          · subst hri; exact ⟨w1, hw1, hW1⟩
          · obtain ⟨w, hw⟩ := hall r (by omega)
            refine ⟨w, hw, no_entry d2 s (i-1) e w ?_⟩
            rw [hw]; exact (O.U_A (by omega) r).mpr (by omega))
        hne hw1 hw2 hW1 hW2
      unfold wcap; omega
    · -- recursive case: largest missing p < i in orbit 2
      obtain ⟨p, hpi, hpabs, hpmax⟩ := exists_greatest (fun r => ¬ Present (run f d2 s e) (iter f r a)) i
        (by
          refine Classical.byContradiction fun h => hall ?_
          intro r hr
          exact Classical.byContradiction fun h' => h ⟨r, hr, h'⟩)
      have hpmax' : ∀ r, p < r → r < i → Present (run f d2 s e) (iter f r a) :=
        fun r h1 h2 => Classical.byContradiction (hpmax r h1 h2)
      -- the orbits disagree on a D_p position at time e (w1 carries a_i only in orbit 2)
      have hdis : ¬ AgreeOn (Dn f a p) (run f d1 s e) (run f d2 s e) := by
        intro hA
        have := hA w1 (Or.inr (by rw [hw1]; exact ⟨i, by omega, rfl⟩))
        exact hu ⟨w1, by rw [this]; exact hw1⟩
      obtain ⟨e', he', hdep⟩ := cut O hC s (by omega) hdis
      have hv' : ¬ Present (run f d2 s e') (iter f p a) := absent_before f d2 hm hpabs e' (by omega)
      obtain ⟨w, hw, hfw⟩ := pair_of_dep hdep hv'
      -- p ≥ 1 by L2(i)
      have hp1 : 1 ≤ p := by
        refine Classical.byContradiction fun h => ?_
        have hp0 : p = 0 := by omega
        rw [hp0] at hw hv'
        exact hv' ((l2 O hC hm e').mp ⟨w, hw⟩)
      obtain ⟨w', hw'ne, hw'⟩ := fires_pair (mixed_n hm) (s := run f d1 s e') hfw
      -- B(p) with the orbits in reversed order
      have hBp := ih p hpi hp1 (by omega) d2 d1 hC.symm e' hv'
        ⟨w, w', hw'ne.symm, hw, by rw [hw', hw]⟩
      -- fresh positions outside W(p) inside W(i), all in the single state run d2 e
      have hret := retention O d2 hm (m := p - 1) (by omega)
        (e0 := e) (by rw [show p - 1 + 1 = p by omega]; exact hpabs) e (Nat.le_refl _)
      have notWp : ∀ w0 l, p ≤ l → run f d2 s e w0 = iter f l a → ¬ U f a (p-1) (s w0) := by
        intro w0 l hl hw0 hU
        have := hret w0 hU
        rw [hw0] at this
        have := (O.U_A (by omega) l).mp this
        omega
      have hfresh := cnt_letters (run f d2 s e)
        (fun w0 => U f a (i-1) (s w0) ∧ ¬ U f a (p-1) (s w0)) (fun r => iter f (p + 1 + r) a)
        (i - p) (i - p - 1) (by omega)
        (fun r r' hr hr' h => by
          have := O.distinct (p+1+r) (p+1+r') (by omega) (by omega) h; omega)
        (by
          intro r hr
          by_cases hri : r = i - p - 1
          · refine ⟨w1, by rw [hw1, show p + 1 + r = i by omega], hW1, ?_⟩
            exact notWp w1 i (by omega) hw1
          · obtain ⟨w0, hw0⟩ := hpmax' (p + 1 + r) (by omega) (by omega)
            refine ⟨w0, hw0, no_entry d2 s (i-1) e w0 ?_, notWp w0 (p+1+r) (by omega) hw0⟩
            rw [hw0]; exact (O.U_A (by omega) _).mpr (by omega))
        hne (by rw [hw1, show p + 1 + (i - p - 1) = i by omega])
        (by rw [hw2, show p + 1 + (i - p - 1) = i by omega])
        ⟨hW1, notWp w1 i (by omega) hw1⟩ ⟨hW2, notWp w2 i (by omega) hw2⟩
      have hsplit := cnt_split (fun w0 => U f a (i-1) (s w0)) (fun w0 => U f a (p-1) (s w0))
      have hsub : cnt (fun w0 => U f a (i-1) (s w0) ∧ U f a (p-1) (s w0)) = wcap f a s p := by
        unfold wcap
        apply cnt_congr
        intro w0
        exact ⟨fun h => h.2, fun h => ⟨U_mono (by omega) h, h⟩⟩
      unfold wcap at hBp ⊢
      rw [hsub] at hsplit
      unfold wcap at hsplit
      omega

/-- the capacity bound for one ordering: a larger counter in orbit 1 at state index `t`
    forces `N = n+1 ≥ k+2`. All premises are dynamics facts proved above. -/
theorem main_bound (O : OrbitCert f a τ L) {k : Nat} (hτk : τ ≤ k) (hk : k < τ + L)
    {d1 d2 : α → Dir} (hC : Contrast d1 d2 a) {s : State α n} (hm : Mixed s) (t : Nat)
    (hgt : Cnt d2 (run f d2 s t) (iter f k a) < Cnt d1 (run f d1 s t) (iter f k a)) :
    k + 2 ≤ n + 1 := by
  have hn := mixed_n hm
  -- 1. causal: t ≥ k
  have htk : k ≤ t := by
    refine Classical.byContradiction fun h => ?_
    have := causal_cnt O hk hC s t (by omega)
    omega
  -- 2. backward positive walk in orbit 1
  have hpos : 0 < Cnt d1 (run f d1 s t) (iter f k a) := by omega
  obtain ⟨b0, hb0, hwalk⟩ := walk_iter f d1 s _ t hpos k htk
  have hwp : ∀ r, r ≤ k → Present (run f d1 s t) (iter f r b0) := by
    intro r hr
    exact present_mono f d1 hm (present_of_Cnt (hwalk r hr)) t (by omega)
  -- 3. the target c occupies two positions
  obtain ⟨w1, hw1, hf1⟩ := (Cnt_pos_iff _ _ _).mp hpos
  obtain ⟨w2, hne21, hw2⟩ := fires_pair hn hf1
  rw [hw1] at hw2
  have hne : w1 ≠ w2 := fun e => hne21 e.symm
  by_cases hrep : ∃ m m', m < m' ∧ m' ≤ k ∧ iter f m b0 = iter f m' b0
  · have hZ := walk_cycle O hτk hk b0 hb0 hrep
    have hZp : ∀ j, τ ≤ j → j < τ + L → Present (run f d1 s t) (iter f j a) := by
      intro j h1 h2
      obtain ⟨u, hu, hue⟩ := hZ j h1 h2
      rw [← hue]; exact hwp u hu
    by_cases htail : ∀ r, r < τ → Present (run f d1 s t) (iter f r a)
    · -- whole orbit present: N ≥ τ+L+1 ≥ k+2
      have := cnt_letters (run f d1 s t) (fun _ => True) (fun r => iter f r a) (τ + L) k hk
        (fun r r' hr hr' h => O.distinct r r' hr hr' h)
        (by
          intro r hr
          by_cases h : r < τ
          · obtain ⟨w, hw⟩ := htail r h; exact ⟨w, hw, trivial⟩
          · obtain ⟨w, hw⟩ := hZp r (by omega) hr; exact ⟨w, hw, trivial⟩)
        hne hw1 hw2 trivial trivial
      rw [cnt_true] at this
      omega
    · -- largest missing tail letter a_i in orbit 1
      obtain ⟨i, hiτ, hiabs, himax⟩ := exists_greatest
        (fun r => ¬ Present (run f d1 s t) (iter f r a)) τ
        (by
          refine Classical.byContradiction fun h => htail ?_
          intro r hr
          exact Classical.byContradiction fun h' => h ⟨r, hr, h'⟩)
      have himax' : ∀ r, i < r → r < τ → Present (run f d1 s t) (iter f r a) :=
        fun r h1 h2 => Classical.byContradiction (himax r h1 h2)
      -- the counters differ, so the orbits disagree on D_i at t
      have hdis : ¬ AgreeOn (Dn f a i) (run f d1 s t) (run f d2 s t) := by
        intro hA
        have := cnt_eq_of_agree hA (c := iter f k a) ⟨k, by omega, rfl⟩
          (hC.same _ (by
            intro hka
            have := O.tail_unique k 0 O.tau1 (by rw [hka]; rfl)
            omega))
        omega
      obtain ⟨e', he', hdep⟩ := cut O hC s hiτ hdis
      have hu' : ¬ Present (run f d1 s e') (iter f i a) := absent_before f d1 hm hiabs e' (by omega)
      obtain ⟨w, hw, hfw⟩ := pair_of_dep (fun h => hdep h.symm) hu'
      have hi1 : 1 ≤ i := by
        refine Classical.byContradiction fun h => ?_
        have hi0 : i = 0 := by omega
        rw [hi0] at hw hu'
        exact hu' ((l2 O hC hm e').mpr ⟨w, hw⟩)
      obtain ⟨w', hw'ne, hw'⟩ := fires_pair hn (s := run f d2 s e') hfw
      have hB := B_bound O hm i hi1 hiτ d1 d2 hC e' hu' ⟨w, w', hw'ne.symm, hw, by rw [hw', hw]⟩
      -- positions outside W(i): cycle with doubled c and a_{i+1} … a_{τ-1}
      have hret := retention O d1 hm (m := i - 1) (by omega)
        (e0 := t) (by rw [show i - 1 + 1 = i by omega]; exact hiabs) t (Nat.le_refl _)
      have notWi : ∀ w0 l, i ≤ l → run f d1 s t w0 = iter f l a → ¬ U f a (i-1) (s w0) := by
        intro w0 l hl hw0 hU
        have := hret w0 hU
        rw [hw0] at this
        have := (O.U_A (by omega) l).mp this
        omega
      have hout := cnt_letters (run f d1 s t) (fun w0 => ¬ U f a (i-1) (s w0))
        (fun r => iter f (i + 1 + r) a) (τ + L - i - 1) (k - i - 1) (by omega)
        (fun r r' hr hr' h => by
          have := O.distinct (i+1+r) (i+1+r') (by omega) (by omega) h; omega)
        (by
          intro r hr
          by_cases h : i + 1 + r < τ
          · obtain ⟨w0, hw0⟩ := himax' (i + 1 + r) (by omega) h
            exact ⟨w0, hw0, notWi w0 _ (by omega) hw0⟩
          · obtain ⟨w0, hw0⟩ := hZp (i + 1 + r) (by omega) (by omega)
            exact ⟨w0, hw0, notWi w0 _ (by omega) hw0⟩)
        hne (by rw [hw1, show i + 1 + (k - i - 1) = k by omega])
        (by rw [hw2, show i + 1 + (k - i - 1) = k by omega])
        (notWi w1 k (by omega) hw1) (notWi w2 k (by omega) hw2)
      have hsplit := cnt_split (fun (_ : Pos n) => True) (fun w0 => U f a (i-1) (s w0))
      rw [cnt_true] at hsplit
      have e1 : cnt (fun w0 => True ∧ U f a (i-1) (s w0)) = wcap f a s i :=
        cnt_congr _ _ (fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
      have e2 : cnt (fun w0 => True ∧ ¬ U f a (i-1) (s w0)) = cnt (fun w0 => ¬ U f a (i-1) (s w0)) :=
        cnt_congr _ _ (fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
      omega
  · -- simple walk: k+1 distinct letters, c doubled
    have := cnt_letters (run f d1 s t) (fun _ => True) (fun r => iter f r b0) (k + 1) k (by omega)
      (by
        intro r r' hr hr' h
        refine Classical.byContradiction fun hne' => hrep ?_
        by_cases hlt : r < r'
        · exact ⟨r, r', hlt, by omega, h⟩
        · exact ⟨r', r, by omega, by omega, h.symm⟩)
      (fun r hr => by obtain ⟨w, hw⟩ := hwp r (by omega); exact ⟨w, hw, trivial⟩)
      hne (by rw [hw1, hb0]) (by rw [hw2, hb0]) trivial trivial
    rw [cnt_true] at this
    omega

end Main

end HSC
