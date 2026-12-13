/-
  Bridge to P2: the premises `split` and `walk` of P2's conditional core are DERIVED here from
  the dynamics, and blindness is re-obtained through a verbatim copy of P2's arithmetic core.
  Also: L3 for reached levels as a corollary of the cut lemma.

  Provenance of the copied core: MIN_LOC_GEN-P4B-P2-UNIVERSAL-SHORT-CYCLE-CLOSURE-001/RESULT/
  LEAN/ShortCycle.lean, SHA-256 784af96a1299208ac10ff5fa347fea7dd19df844d819c5dd38288bbd3ebd0209,
  theorems `nestedCapacity` and `observationBound` (renamed with prefix `P2_`; statements and
  proofs unchanged up to the induction-case label).
-/
import HSC.Main

namespace HSC

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## Copied P2 arithmetic core (no dynamics) -/

theorem P2_nestedCapacity (w : Nat → Nat) (event : Nat → Prop)
    (split : ∀ i, event i →
      i + 2 ≤ w i ∨ ∃ p < i, event p ∧ w p + (i - p) + 1 ≤ w i) :
    ∀ i, event i → i + 2 ≤ w i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    rcases split i hi with direct | ⟨p, hp, he, hcost⟩
    · exact direct
    · have hsmall := ih p hp he
      omega

theorem P2_observationBound (n k cycle tail : Nat) (w : Nat → Nat) (event : Nat → Prop)
    (dist : k < tail + cycle)
    (split : ∀ i, event i →
      i + 2 ≤ w i ∨ ∃ p < i, event p ∧ w p + (i-p) + 1 ≤ w i)
    (walk : k + 2 ≤ n ∨ tail + cycle + 1 ≤ n ∨
      ∃ i < tail, event i ∧ w i + cycle + (tail-i) ≤ n) : k + 2 ≤ n := by
  rcases walk with direct | full | ⟨i, hi, he, hc⟩
  · exact direct
  · omega
  · have hcut := P2_nestedCapacity w event split i he
    omega

variable {α : Type} [DecidableEq α]

section BridgeSec

variable {n : Nat} {f : α → α} {a : α} {τ L : Nat}

/-- B(i) with a fixed ordering: `a_i` absent in orbit 1, two distinct `a_i` in orbit 2 -/
def Bgen (f : α → α) (a : α) (d1 d2 : α → Dir) (s : State α n) (i : Nat) : Prop :=
  ∃ e, ¬ Present (run f d1 s e) (iter f i a) ∧
    ∃ w1 w2, w1 ≠ w2 ∧ run f d2 s e w1 = iter f i a ∧ run f d2 s e w2 = iter f i a

/-- P2's event `B(i)`: either ordering of the two orbits, `1 ≤ i < τ` -/
def Bev (f : α → α) (a : α) (τ : Nat) (dx dy : α → Dir) (s : State α n) (i : Nat) : Prop :=
  1 ≤ i ∧ i < τ ∧ (Bgen f a dx dy s i ∨ Bgen f a dy dx s i)

/-- one split step, from the dynamics (no induction hypothesis) -/
theorem split_step (O : OrbitCert f a τ L) {s : State α n} (hm : Mixed s) {d1 d2 : α → Dir}
    (hC : Contrast d1 d2 a) {i : Nat} (hi1 : 1 ≤ i) (hi : i < τ) (hB : Bgen f a d1 d2 s i) :
    i + 2 ≤ wcap f a s i ∨
      ∃ p < i, 1 ≤ p ∧ Bgen f a d2 d1 s p ∧ wcap f a s p + (i - p) + 1 ≤ wcap f a s i := by
  obtain ⟨e, hu, w1, w2, hne, hw1, hw2⟩ := hB
  have hu' := absent_before f d1 hm hu
  have horig := origin O hC s hi1 hi hu'
  have hW1 : U f a (i-1) (s w1) :=
    horig e (Nat.le_refl _) w1 (by rw [hw1]; exact U_self i) (by rw [hw1]; exact fwd_A i)
  have hW2 : U f a (i-1) (s w2) :=
    horig e (Nat.le_refl _) w2 (by rw [hw2]; exact U_self i) (by rw [hw2]; exact fwd_A i)
  by_cases hall : ∀ r, r < i → Present (run f d2 s e) (iter f r a)
  · left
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
  · right
    obtain ⟨p, hpi, hpabs, hpmax⟩ := exists_greatest (fun r => ¬ Present (run f d2 s e) (iter f r a)) i
      (by
        refine Classical.byContradiction fun h => hall ?_
        intro r hr
        exact Classical.byContradiction fun h' => h ⟨r, hr, h'⟩)
    have hpmax' : ∀ r, p < r → r < i → Present (run f d2 s e) (iter f r a) :=
      fun r h1 h2 => Classical.byContradiction (hpmax r h1 h2)
    have hdis : ¬ AgreeOn (Dn f a p) (run f d1 s e) (run f d2 s e) := by
      intro hA
      have := hA w1 (Or.inr (by rw [hw1]; exact ⟨i, by omega, rfl⟩))
      exact hu ⟨w1, by rw [this]; exact hw1⟩
    obtain ⟨e', he', hdep⟩ := cut O hC s (by omega) hdis
    have hv' : ¬ Present (run f d2 s e') (iter f p a) := absent_before f d2 hm hpabs e' (by omega)
    obtain ⟨w, hw, hfw⟩ := pair_of_dep hdep hv'
    have hp1 : 1 ≤ p := by
      refine Classical.byContradiction fun h => ?_
      have hp0 : p = 0 := by omega
      rw [hp0] at hw hv'
      exact hv' ((l2 O hC hm e').mp ⟨w, hw⟩)
    obtain ⟨w', hw'ne, hw'⟩ := fires_pair (mixed_n hm) (s := run f d1 s e') hfw
    refine ⟨p, hpi, hp1, ⟨e', hv', w, w', hw'ne.symm, hw, by rw [hw', hw]⟩, ?_⟩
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
    rw [hsub] at hsplit
    unfold wcap at hsplit ⊢
    omega

/-- **SPLIT_FROM_DYNAMICS**: P2's `split` premise holds for the event `Bev`. -/
theorem split_from_dynamics (O : OrbitCert f a τ L) {s : State α n} (hm : Mixed s)
    {dx dy : α → Dir} (hC : Contrast dx dy a) :
    ∀ i, Bev f a τ dx dy s i →
      i + 2 ≤ wcap f a s i ∨ ∃ p < i, Bev f a τ dx dy s p ∧ wcap f a s p + (i - p) + 1 ≤ wcap f a s i := by
  intro i ⟨hi1, hi, hB⟩
  rcases hB with hB | hB
  · rcases split_step O hm hC hi1 hi hB with h | ⟨p, hp, hp1, hBp, hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨p, hp, ⟨hp1, by omega, Or.inr hBp⟩, hc⟩
  · rcases split_step O hm hC.symm hi1 hi hB with h | ⟨p, hp, hp1, hBp, hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨p, hp, ⟨hp1, by omega, Or.inl hBp⟩, hc⟩

/-- the walk alternatives for one ordering (orbit 1 has the larger counter) -/
theorem walk_one (O : OrbitCert f a τ L) {k : Nat} (hτk : τ ≤ k) (hk : k < τ + L)
    {d1 d2 : α → Dir} (hC : Contrast d1 d2 a) {s : State α n} (hm : Mixed s) (t : Nat)
    (hgt : Cnt d2 (run f d2 s t) (iter f k a) < Cnt d1 (run f d1 s t) (iter f k a)) :
    k + 2 ≤ n + 1 ∨ τ + L + 1 ≤ n + 1 ∨
      ∃ i < τ, (1 ≤ i ∧ Bgen f a d1 d2 s i) ∧ wcap f a s i + L + (τ - i) ≤ n + 1 := by
  have hn := mixed_n hm
  have htk : k ≤ t := by
    refine Classical.byContradiction fun h => ?_
    have := causal_cnt O hk hC s t (by omega)
    omega
  have hpos : 0 < Cnt d1 (run f d1 s t) (iter f k a) := by omega
  obtain ⟨b0, hb0, hwalk⟩ := walk_iter f d1 s _ t hpos k htk
  have hwp : ∀ r, r ≤ k → Present (run f d1 s t) (iter f r b0) := by
    intro r hr
    exact present_mono f d1 hm (present_of_Cnt (hwalk r hr)) t (by omega)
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
    · right; left
      have := cnt_letters (run f d1 s t) (fun _ => True) (fun r => iter f r a) (τ + L) k hk
        (fun r r' hr hr' h => O.distinct r r' hr hr' h)
        (by
          intro r hr
          by_cases h : r < τ
          · obtain ⟨w, hw⟩ := htail r h; exact ⟨w, hw, trivial⟩
          · obtain ⟨w, hw⟩ := hZp r (by omega) hr; exact ⟨w, hw, trivial⟩)
        hne hw1 hw2 trivial trivial
      rw [cnt_true] at this
      exact this
    · right; right
      obtain ⟨i, hiτ, hiabs, himax⟩ := exists_greatest
        (fun r => ¬ Present (run f d1 s t) (iter f r a)) τ
        (by
          refine Classical.byContradiction fun h => htail ?_
          intro r hr
          exact Classical.byContradiction fun h' => h ⟨r, hr, h'⟩)
      have himax' : ∀ r, i < r → r < τ → Present (run f d1 s t) (iter f r a) :=
        fun r h1 h2 => Classical.byContradiction (himax r h1 h2)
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
      refine ⟨i, hiτ, ⟨hi1, e', hu', w, w', hw'ne.symm, hw, by rw [hw', hw]⟩, ?_⟩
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
  · left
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
    exact this

/-- **WALK_FROM_DYNAMICS**: P2's `walk` premise (with `n := N`, `cycle := L`, `tail := τ`,
    `w := wcap`, `event := Bev`) holds for every differing readout of a mixed seed. -/
theorem walk_from_dynamics (O : OrbitCert f a τ L) {k : Nat} (hτk : τ ≤ k) (hk : k < τ + L)
    {dx dy : α → Dir} (hC : Contrast dx dy a) {s : State α n} (hm : Mixed s) (t : Nat)
    (hne : Cnt dx (run f dx s t) (iter f k a) ≠ Cnt dy (run f dy s t) (iter f k a)) :
    k + 2 ≤ n + 1 ∨ τ + L + 1 ≤ n + 1 ∨
      ∃ i < τ, Bev f a τ dx dy s i ∧ wcap f a s i + L + (τ - i) ≤ n + 1 := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · rcases walk_one O hτk hk hC.symm hm t h with h1 | h1 | ⟨i, hi, ⟨hi1, hB⟩, hc⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨i, hi, ⟨hi1, hi, Or.inr hB⟩, hc⟩)
  · rcases walk_one O hτk hk hC hm t h with h1 | h1 | ⟨i, hi, ⟨hi1, hB⟩, hc⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨i, hi, ⟨hi1, hi, Or.inl hB⟩, hc⟩)

end BridgeSec

/-- **HSC_blind via the P2 route**: the copied P2 core, fed with premises derived above. -/
theorem HSC_blind_P2route {f : α → α} {dx dy : α → Dir} {a : α} {k τ L : Nat}
    (S : SC f dx dy a k τ L) {n : Nat} (hn : n + 1 < k + 2) (s : State α n) (t : Nat)
    (ht : 1 ≤ t) : readout f dx s (iter f k a) t = readout f dy s (iter f k a) t := by
  show Cnt dx (run f dx s (t-1)) (iter f k a) = Cnt dy (run f dy s (t-1)) (iter f k a)
  by_cases hc : Const s
  · exact homogeneous_blind f S.contrast hc _ _
  · have hm := not_const_mixed hc
    refine Classical.byContradiction fun hne => ?_
    have := P2_observationBound (n + 1) k L τ (wcap f a s) (Bev f a τ dx dy s) S.kcyc
      (split_from_dynamics S.orbit hm S.contrast)
      (walk_from_dynamics S.orbit S.tauk S.kcyc S.contrast hm (t-1) hne)
    omega

/-- **L3 for reached levels** (corrected P1-L3): if the carriers of `a_h` differ at time `t`,
    then for every tail level `p < h` the departure sets of `a_p` differ at some `e < t`.
    Nothing is asserted for levels that are never reached. -/
theorem l3_reached {n : Nat} {f : α → α} {a : α} {τ L : Nat} (O : OrbitCert f a τ L)
    {d1 d2 : α → Dir} (hC : Contrast d1 d2 a) (s : State α n) {h p t : Nat} (hph : p < h)
    (hpτ : p < τ) (hdiff : ∃ w, ¬ (run f d1 s t w = iter f h a ↔ run f d2 s t w = iter f h a)) :
    ∃ e, e < t ∧ ¬ DepAgree d1 d2 (run f d1 s e) (run f d2 s e) (iter f p a) := by
  apply cut O hC s hpτ
  intro hA
  obtain ⟨w, hw⟩ := hdiff
  apply hw
  constructor
  · intro h1
    rw [← hA w (Or.inl (by rw [h1]; exact ⟨h, by omega, rfl⟩))]; exact h1
  · intro h2
    rw [hA w (Or.inr (by rw [h2]; exact ⟨h, by omega, rfl⟩))]; exact h2


/-- **L2(ii)** (P1-L2, L/R contrast): at any time where the two orbits differ somewhere,
    both `a_0` and `a_1` are present in both orbits (mixed seed). -/
theorem l2_divergence {n : Nat} {f : α → α} {dx dy : α → Dir} {a : α} (hxa : dx a = .L)
    (hya : dy a = .R) (hsame : ∀ j, j ≠ a → dx j = dy j) {s : State α n} (hm : Mixed s) :
    ∀ e, (∃ w, run f dx s e w ≠ run f dy s e w) →
      Present (run f dx s e) a ∧ Present (run f dy s e) a ∧
      Present (run f dx s e) (iter f 1 a) ∧ Present (run f dy s e) (iter f 1 a) := by
  intro e
  induction e with
  | zero => intro ⟨w, hw⟩; exact absurd rfl hw
  | succ e ih =>
    intro hdiff
    by_cases hd : ∃ w, run f dx s e w ≠ run f dy s e w
    · obtain ⟨h1, h2, h3, h4⟩ := ih hd
      exact ⟨persist f dx (run_mixed f dx hm e) h1, persist f dy (run_mixed f dy hm e) h2,
        persist f dx (run_mixed f dx hm e) h3, persist f dy (run_mixed f dy hm e) h4⟩
    · have heq : run f dx s e = run f dy s e := by
        funext w; exact Classical.byContradiction fun h => hd ⟨w, h⟩
      obtain ⟨w0, hw0⟩ := hdiff
      have hx : run f dx s (e+1) w0 = step f dx (run f dx s e) w0 := rfl
      have hy : run f dy s (e+1) w0 = step f dy (run f dy s e) w0 := rfl
      rw [hx, hy, ← heq] at hw0
      -- the firing differs at w0, which forces the letter a
      have hfd : firesB dx (run f dx s e) w0 ≠ firesB dy (run f dx s e) w0 := by
        intro h; apply hw0; unfold step; rw [h]
      have hb : run f dx s e w0 = a := by
        refine Classical.byContradiction fun hba => hfd ?_
        unfold firesB; rw [hsame _ hba]
      have hpa : Present (run f dx s e) a := ⟨w0, hb⟩
      have pa_x := persist f dx (run_mixed f dx hm e) hpa
      have pa_y := persist f dy (run_mixed f dy hm e) (heq ▸ hpa)
      refine ⟨pa_x, pa_y, ?_⟩
      have fx : firesB dx (run f dx s e) w0 = true ↔ run f dx s e (prv w0) = a := by
        unfold firesB; rw [hb, hxa]; simp
      have fy : firesB dy (run f dx s e) w0 = true ↔ run f dx s e (nxt w0) = a := by
        unfold firesB; rw [hb, hya]; simp
      cases hfx : firesB dx (run f dx s e) w0
      · -- y fires at w0: nxt w0 carries a; x fires at nxt w0
        have hfy : firesB dy (run f dx s e) w0 = true := by
          cases h : firesB dy (run f dx s e) w0
          · rw [hfx, h] at hfd; exact absurd rfl hfd
          · rfl
        have hn := fy.mp hfy
        constructor
        · refine ⟨nxt w0, ?_⟩
          show step f dx (run f dx s e) (nxt w0) = iter f 1 a
          have : firesB dx (run f dx s e) (nxt w0) = true := by
            unfold firesB; rw [hn, hxa, prv_nxt, hb]; simp
          rw [step_fire this, hn]; rfl
        · refine ⟨w0, ?_⟩
          show step f dy (run f dy s e) w0 = iter f 1 a
          rw [← heq, step_fire hfy, hb]; rfl
      · have hp := fx.mp hfx
        constructor
        · refine ⟨w0, ?_⟩
          show step f dx (run f dx s e) w0 = iter f 1 a
          rw [step_fire hfx, hb]; rfl
        · refine ⟨prv w0, ?_⟩
          show step f dy (run f dy s e) (prv w0) = iter f 1 a
          have : firesB dy (run f dx s e) (prv w0) = true := by
            unfold firesB; rw [hp, hya, nxt_prv, hb]; simp
          rw [← heq, step_fire this, hp]; rfl

end HSC
