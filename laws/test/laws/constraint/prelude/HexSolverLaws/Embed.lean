module

public import Lynx

set_option warningAsError true

@[expose] public section

namespace HexSolverLaws

theorem countP_lt {α} (p q : α → Bool) (l : List α) (sub : ∀ x ∈ l, p x → q x)
    (y : α) (mem : y ∈ l) (qy : q y) (py : ¬ p y) : l.countP p < l.countP q := by
  induction l with
  | nil => simp at mem
  | cons x xs ih =>
    simp only [List.countP_cons]
    have le : xs.countP p ≤ xs.countP q :=
      List.countP_mono_left (fun z hz pz => sub z (List.mem_cons_of_mem _ hz) pz)
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [qy, py]; omega
    · have := ih (fun z hz pz => sub z (List.mem_cons_of_mem _ hz) pz) mem
      by_cases px : p x
      · simp [px, sub x (List.mem_cons_self) px]; omega
      · by_cases qx : q x <;> simp [px, qx] <;> omega

/-- Any finite set ordered by a total preorder embeds into the integers. -/
theorem embed {α} (cmp : α → α → Ordering)
    (swap : ∀ a b, cmp a b = (cmp b a).swap)
    (trans : ∀ a b c, (cmp a b).isLE → (cmp b c).isLE → (cmp a c).isLE) (l : List α) :
    ∃ f : α → Int, ∀ a ∈ l, ∀ b ∈ l, cmp a b = compare (f a) (f b) := by
  have refl : ∀ a, cmp a a = .eq := by
    intro a; have := swap a a; cases h : cmp a a <;> rw [h] at this <;> simp [Ordering.swap] at this ⊢
  have lt_iff : ∀ a b, cmp a b = .lt ↔ cmp b a = .gt := by
    intro a b; rw [swap a b]; cases cmp b a <;> simp [Ordering.swap]
  have lt_trans : ∀ a b c, cmp a b = .lt → (cmp b c).isLE → cmp a c = .lt := by
    intro a b c ab bc
    have ac := trans a b c (by simp [ab]) bc
    cases h : cmp a c
    · rfl
    · have ca : (cmp c a).isLE := by rw [swap, h]; rfl
      have ba := trans b c a bc ca
      rw [swap, ab] at ba; simp [Ordering.swap] at ba
    · simp [h] at ac
  have le_lt : ∀ a b c, (cmp a b).isLE → cmp b c = .lt → cmp a c = .lt := by
    intro a b c ab bc
    have ac := trans a b c ab (by simp [bc])
    cases h : cmp a c
    · rfl
    · have ca : (cmp c a).isLE := by rw [swap, h]; rfl
      have cb := trans c a b ca ab
      rw [swap, bc] at cb; simp [Ordering.swap] at cb
    · simp [h] at ac
  refine ⟨fun a => (l.countP fun x => cmp x a == .lt : Nat), ?_⟩
  have strict : ∀ a ∈ l, ∀ b ∈ l, cmp a b = .lt →
      (l.countP fun x => cmp x a == .lt) < (l.countP fun x => cmp x b == .lt) := by
    intro a ha b _ ab
    apply countP_lt _ _ l _ a ha (by simp [ab]) (by simp [refl])
    intro x _ xa
    simp at xa ⊢
    exact lt_trans x a b xa (by simp [ab])
  intro a ha b hb
  cases h : cmp a b
  · have := strict a ha b hb h; exact (Int.compare_eq_lt.mpr (by dsimp only; omega)).symm
  · have same : (l.countP fun x => cmp x a == .lt) = (l.countP fun x => cmp x b == .lt) := by
      apply List.countP_congr
      intro x _
      simp only [beq_iff_eq]
      constructor
      · intro xa; exact lt_trans x a b xa (by simp [h])
      · intro xb
        have ba : (cmp b a).isLE := by rw [swap, h]; rfl
        exact lt_trans x b a xb ba
    simp [same]
  · have := strict b hb a ha ((lt_iff b a).mpr h); exact (Int.compare_eq_gt.mpr (by dsimp only; omega)).symm

end HexSolverLaws
