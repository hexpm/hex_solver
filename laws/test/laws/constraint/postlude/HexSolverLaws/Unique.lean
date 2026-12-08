module

public import Lynx
public import HexSolverLaws.AllAny

@[expose] public section

open Lynx

/-!
Constraints `constraint?/1` accepts that allow the same versions are equal.
The pieces of such constraints are in the canonical form of
`Range.normalize/1` and have versions between them, so the first pieces of two
of them allow the same versions, and so do the rest.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

/-! ### Pieces -/

/-- Ranges whose bounds `allows_lower?/2` and `allows_higher?/2` can't tell apart. -/
theorem req_of (x y : RM) (h1 : alower x y = false) (h2 : alower y x = false) (h3 : ahigher x y = false)
    (h4 : ahigher y x = false) (lx : x.lo = none → x.il = false) (ly : y.lo = none → y.il = false)
    (hx : x.hi = none → x.ih = false) (hy : y.hi = none → y.ih = false) : req x y = true := by
  obtain ⟨lo, hi, il, ih, a⟩ := x
  obtain ⟨lo', hi', il', ih', a'⟩ := y
  simp only at lx ly hx hy
  simp only [req, oeq, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · cases lo <;> cases lo' <;> simp_all [alower]
    rename_i a b
    revert h1 h2; rw [vc_swap b a]; cases vc a b <;> simp
  · cases hi <;> cases hi' <;> simp_all [ahigher]
    rename_i a b
    revert h3 h4; rw [vc_swap b a]; cases vc a b <;> simp
  · cases lo <;> cases lo' <;> simp_all [alower]
    rename_i a b
    revert h1 h2; rw [vc_swap b a]; cases vc a b <;> cases il <;> cases il' <;> simp
  · cases hi <;> cases hi' <;> simp_all [ahigher]
    rename_i a b
    revert h3 h4; rw [vc_swap b a]; cases vc a b <;> cases ih <;> cases ih' <;> simp

/-- Two pieces in canonical form that allow the same versions are equal. -/
theorem piece_unique (p q : CM) (hp : CanonP p) (hq : CanonP q) (same : ∀ v, VOK v → allowsC p v = allowsC q v) :
    ceq p q = true := by
  cases p with
  | ver w =>
    cases q with
    | ver x =>
      have := same w hp
      simp only [allowsC, vc_refl, beq_self_eq_true] at this
      simp only [ceq, beq_iff_eq]
      have e : vc x w = .eq := by simpa using this.symm
      rw [vc_swap, e]; rfl
    | range r =>
      exact absurd (fun v hv av => by
        rw [allows_point, ← show allowsC (.ver w) v = (vc w v == .eq) from rfl, same v hv]; exact av)
        (two_versions r hq.1 hq.2 w)
    | _ => exact hq.elim
  | range r =>
    cases q with
    | ver x =>
      exact absurd (fun v hv av => by
        rw [allows_point, ← show allowsC (.ver x) v = (vc x v == .eq) from rfl, ← same v hv]; exact av)
        (two_versions r hp.1 hp.2 x)
    | range s =>
      have s1 : SubR s r := fun v hv av => by rw [← allowsC_range r, same v hv]; exact av
      have s2 : SubR r s := fun v hv av => by rw [← allowsC_range s, ← same v hv]; exact av
      have e1 := (sub_range r s hp.1 hq.1 hp.2 hq.2).mpr s1
      have e2 := (sub_range s r hq.1 hp.1 hq.2 hp.2).mpr s2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at e1 e2
      exact req_of r s e2.1 e1.1 e2.2 e1.2 (fun h => canonLo_none (h ▸ hp.1.1))
        (fun h => canonLo_none (h ▸ hq.1.1)) (fun h => canonHi_none (h ▸ hp.1.2.1))
        (fun h => canonHi_none (h ▸ hq.1.2.1))
    | _ => exact hq.elim
  | _ => exact hp.elim

/-! ### Ordered pieces -/

/-- A version of a piece is in no later piece. -/
theorem later_out {x y : RM} (g : GapR x y) {v : VS} (hv : VOK v) (ax : allowsR x v = true) :
    allowsR y v = false := by
  obtain ⟨gg, -, bl, ab⟩ := g
  cases e : allowsR y v
  · rfl
  · have := vc_lt_trans' (bl v hv ax) (ab v hv e)
    rw [vc_refl] at this; cases this

theorem anyC_tail_out (p : CM) (ps : List CM) (hp : CanonP p) (hps : ∀ c ∈ ps, CanonP c)
    (pp : ((p :: ps).map toR).Pairwise GapR) (v : VS) (hv : VOK v) (av : allowsC p v = true) :
    anyC ps v = false := by
  apply List.any_eq_false.mpr
  intro c hc ac
  have g := List.rel_of_pairwise_cons (List.map_cons ▸ pp) (List.mem_map_of_mem (f := toR) hc)
  rw [← allows_toR' p (canonP_isPiece hp)] at av
  have := later_out g hv av
  rw [allows_toR' c (canonP_isPiece (hps c hc))] at this
  rw [this] at ac
  cases ac

theorem nonE_any {qs : List CM} (hq : ∀ q ∈ qs, CanonP q) (ne : qs ≠ []) : ∃ v, VOK v ∧ anyC qs v = true := by
  match qs, ne with
  | q :: _, _ =>
    obtain ⟨v, hv, av⟩ := canonP_nonE (hq q List.mem_cons_self)
    rw [allows_toR' q (canonP_isPiece (hq q List.mem_cons_self))] at av
    exact ⟨v, hv, by simp [anyC, av]⟩

/-- The first piece of ordered pieces is within the first piece of ordered
pieces that allow the same versions. -/
theorem first_within (p q : CM) (ps qs : List CM) (cp : ∀ c ∈ p :: ps, CanonP c) (cq : ∀ c ∈ q :: qs, CanonP c)
    (chq : ChainR ((q :: qs).map toR)) (pp : ((p :: ps).map toR).Pairwise GapR)
    (pq : ((q :: qs).map toR).Pairwise GapR) (same : ∀ v, VOK v → anyC (p :: ps) v = anyC (q :: qs) v) :
    (∃ x ∈ q :: qs, SubR (toR p) (toR x)) → (∃ y ∈ p :: ps, SubR (toR q) (toR y)) → SubR (toR p) (toR q) := by
  intro ⟨x, hx, sx⟩ ⟨y, hy, sy⟩
  have hp := cp p List.mem_cons_self
  have hq := cq q List.mem_cons_self
  rcases List.mem_cons.mp hx with rfl | hx
  · exact sx
  exfalso
  -- `p` lies above the gap after `q`
  obtain ⟨g, -, blq, abx⟩ := List.rel_of_pairwise_cons (List.map_cons ▸ pq) (List.mem_map_of_mem (f := toR) hx)
  obtain ⟨u, hu, au⟩ := canonP_nonE hp
  obtain ⟨w, hw, aw⟩ := canonP_nonE hq
  have gu := abx u hu (sx u hu au)
  have wg := blq w hw aw
  rcases List.mem_cons.mp hy with rfl | hy
  · have := blq (w) hw aw
    have pw := sy w hw aw
    -- `w` is in `p`, so above `g`
    have := abx w hw (sx w hw pw)
    exact vc_irrefl wg (by rw [this]; simp)
  · obtain ⟨g2, -, blp, aby⟩ := List.rel_of_pairwise_cons (List.map_cons ▸ pp) (List.mem_map_of_mem (f := toR) hy)
    have := vc_lt_trans' (blp u hu au) (aby w hw (sy w hw aw))
    exact vc_irrefl this (by rw [vc_lt_trans' wg gu]; simp)

/-- Pieces equal one by one, as `==/2` compares them. -/
def AllCeq : List CM → List CM → Prop
  | [], [] => True
  | p :: ps, q :: qs => ceq p q = true ∧ AllCeq ps qs
  | _, _ => False

/-- Ordered pieces in canonical form that allow the same versions are equal. -/
theorem unique_list : ∀ (ps qs : List CM), (∀ p ∈ ps, CanonP p) → (∀ q ∈ qs, CanonP q) →
    ChainR (ps.map toR) → ChainR (qs.map toR) → (∀ v, VOK v → anyC ps v = anyC qs v) →
    AllCeq ps qs
  | [], [], _, _, _, _, _ => trivial
  | [], q :: qs, _, cq, _, _, same => by
    obtain ⟨v, hv, av⟩ := nonE_any cq (by simp)
    rw [← same v hv] at av; simp [anyC] at av
  | p :: ps, [], cp, _, _, _, same => by
    obtain ⟨v, hv, av⟩ := nonE_any cp (by simp)
    rw [same v hv] at av; simp [anyC] at av
  | p :: ps, q :: qs, cp, cq, chp, chq, same => by
    have hp := cp p List.mem_cons_self
    have hq := cq q List.mem_cons_self
    have nep : ∀ x ∈ (p :: ps).map toR, NonE x := fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact canonP_nonE (cp c hc)
    have neq : ∀ x ∈ (q :: qs).map toR, NonE x := fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact canonP_nonE (cq c hc)
    have pp := chain_pairwise _ nep chp
    have pq := chain_pairwise _ neq chq
    have within : ∀ (a : CM) (as : List CM) (b : CM) (bs : List CM), (∀ c ∈ a :: as, CanonP c) →
        (∀ c ∈ b :: bs, CanonP c) → ChainR ((b :: bs).map toR) →
        (∀ v, VOK v → anyC (a :: as) v = anyC (b :: bs) v) → ∃ x ∈ b :: bs, SubR (toR a) (toR x) := by
      intro a as b bs ca cb chb sm
      have neb : ∀ x ∈ (b :: bs).map toR, NonE x := fun x hx => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact canonP_nonE (cb c hc)
      obtain ⟨x, hx, sx⟩ := convex (toR a) ((b :: bs).map toR) neb chb (canonP_nonE (ca a List.mem_cons_self))
        (fun v hv av => by
          rw [allows_toR' a (canonP_isPiece (ca a List.mem_cons_self))] at av
          have : anyC (b :: bs) v = true := by rw [← sm v hv]; simp [anyC, av]
          simp only [anyC, List.any_eq_true] at this
          obtain ⟨c, hc, ac⟩ := this
          exact ⟨toR c, List.mem_map_of_mem hc, by rwa [allows_toR' c (canonP_isPiece (cb c hc))]⟩)
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact ⟨c, hc, sx⟩
    have s1 := first_within p q ps qs cp cq chq pp pq same (within p ps q qs cp cq chq same)
      (within q qs p ps cq cp chp (fun v hv => (same v hv).symm))
    have s2 := first_within q p qs ps cq cp chp pq pp (fun v hv => (same v hv).symm)
      (within q qs p ps cq cp chp (fun v hv => (same v hv).symm)) (within p ps q qs cp cq chq same)
    have eq : ∀ v, VOK v → allowsC p v = allowsC q v := by
      intro v hv
      rw [← allows_toR' p (canonP_isPiece hp), ← allows_toR' q (canonP_isPiece hq)]
      cases e : allowsR (toR p) v
      · cases f : allowsR (toR q) v
        · rfl
        · rw [s2 v hv f] at e; cases e
      · rw [s1 v hv e]
    refine ⟨piece_unique p q hp hq eq, ?_⟩
    apply unique_list ps qs (fun c hc => cp c (List.mem_cons_of_mem _ hc))
      (fun c hc => cq c (List.mem_cons_of_mem _ hc)) (chainR_tail chp) (chainR_tail chq)
    intro v hv
    by_cases a : allowsC p v = true
    · rw [anyC_tail_out p ps hp (fun c hc => cp c (List.mem_cons_of_mem _ hc)) pp v hv a,
        anyC_tail_out q qs hq (fun c hc => cq c (List.mem_cons_of_mem _ hc)) pq v hv (by rwa [← eq v hv])]
    · have a' : allowsC p v = false := by simpa using a
      have := same v hv
      simp only [anyC, List.any_cons, a', ← eq v hv, Bool.false_or] at this
      exact this

/-! ### Constraints -/

/-- The pieces of a constraint. -/
def piecesG : GM → List CM
  | .one .empty => []
  | .one c => [c]
  | .union ps => ps

theorem piecesG_ok (g : GM) (hg : ValidG g) :
    (∀ c ∈ piecesG g, CanonP c) ∧ ChainR ((piecesG g).map toR) ∧ ∀ v, allowsG g v = anyC (piecesG g) v := by
  match g, hg with
  | .one .empty, _ => exact ⟨by simp [piecesG], trivial, fun v => rfl⟩
  | .one (.ver w), hw =>
    exact ⟨by simp [piecesG]; exact hw, trivial, fun v => by simp [piecesG, allowsG, anyC]⟩
  | .one (.range r), hr =>
    exact ⟨by simp [piecesG]; exact hr, trivial, fun v => by simp [piecesG, allowsG, anyC]⟩
  | .one .any, h => exact h.elim
  | .union ps, ⟨_, oks, chain⟩ =>
    have cp : ∀ c ∈ ps, CanonP c := fun c hc => pieceOK_canonP (oks c hc)
    exact ⟨cp, chainA_chainR ps cp chain, fun v => rfl⟩

theorem teq_list : ∀ (ps qs : List CM), AllCeq ps qs → teq (Term.list (ps.map CM.term)) (Term.list (qs.map CM.term))
  | [], [], _ => Term.compare_self _
  | p :: ps, q :: qs, ⟨e, h⟩ => by
    simp only [List.map_cons]
    show Term.compare (Term.fuel _ _) _ _ = .eq
    rw [Term.compare_cons, (ceq_teq p q).mpr e, teq_list ps qs h]
    rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem teq_union (ps qs : List CM) (h : AllCeq ps qs) : teq (unionL ps) (unionL qs) := by
  apply Term.map_compare_eq_of_lookup
  intro k
  simp only [Term.mapLookup, List.find?_cons]
  by_cases h1 : Term.equalExact (Term.fuel k (.atom "__struct__")) k (.atom "__struct__") = true
  · simp only [h1]
    exact Option.Rel.some (Term.compare_self _)
  · by_cases h2 : Term.equalExact (Term.fuel k (.atom "ranges")) k (.atom "ranges") = true
    · simp only [h1, h2]
      exact Option.Rel.some (teq_list ps qs h)
    · simp only [h1, h2]
      exact Option.Rel.none

/-- Constraints `constraint?/1` accepts that allow the same versions are equal. -/
theorem unique_gm (a b : GM) (ha : ValidG a) (hb : ValidG b) (same : ∀ v, VOK v → allowsG a v = allowsG b v) :
    teq a.term b.term := by
  obtain ⟨ca, cha, sa⟩ := piecesG_ok a ha
  obtain ⟨cb, chb, sb⟩ := piecesG_ok b hb
  have u := unique_list _ _ ca cb cha chb (fun v hv => by rw [← sa, ← sb, same v hv])
  match a, ha, b, hb, u with
  | .one .any, h, _, _, _ => exact h.elim
  | _, _, .one .any, h, _ => exact h.elim
  | .one .empty, _, .one .empty, _, _ => exact Term.compare_self _
  | .one (.ver w), _, .one (.ver x), _, u => exact (ceq_teq _ _).mpr u.1
  | .one (.ver w), _, .one (.range r), _, u => exact (ceq_teq _ _).mpr u.1
  | .one (.range l), _, .one (.ver x), _, u => exact (ceq_teq _ _).mpr u.1
  | .one (.range l), _, .one (.range r), _, u => exact (ceq_teq _ _).mpr u.1
  | .union ps, _, .union qs, _, u => exact teq_union ps qs u
  | .one .empty, _, .one (.ver _), _, u => exact u.elim
  | .one .empty, _, .one (.range _), _, u => exact u.elim
  | .one (.ver _), _, .one .empty, _, u => exact u.elim
  | .one (.range _), _, .one .empty, _, u => exact u.elim
  | .one .empty, _, .union qs, ⟨hl, _⟩, u =>
    match qs, hl, u with
    | _ :: _, _, u => exact u.elim
  | .union ps, ⟨hl, _⟩, .one .empty, _, u =>
    match ps, hl, u with
    | _ :: _, _, u => exact u.elim
  | .one (.ver _), _, .union qs, ⟨hl, _⟩, u =>
    match qs, hl, u with
    | _ :: _ :: _, _, u => exact u.2.elim
  | .one (.range _), _, .union qs, ⟨hl, _⟩, u =>
    match qs, hl, u with
    | _ :: _ :: _, _, u => exact u.2.elim
  | .union ps, ⟨hl, _⟩, .one (.ver _), _, u =>
    match ps, hl, u with
    | _ :: _ :: _, _, u => exact u.2.elim
  | .union ps, ⟨hl, _⟩, .one (.range _), _, u =>
    match ps, hl, u with
    | _ :: _ :: _, _, u => exact u.2.elim

theorem same_versions_equal (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «same_versions_equal:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «same_versions_equal:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «same_versions_equal:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hl, hr⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨K1, h1⟩ := all_gm a b va vb
  obtain ⟨K2, h2⟩ := all_gm b a vb va
  refine ⟨K1 + K2, fun depth hd => ?_⟩
  have e1 := h1 (depth - K1)
  have e2 := h2 (depth - K2)
  rw [show depth - K1 + K1 = depth by omega] at e1
  rw [show depth - K2 + K2 = depth by omega] at e2
  simp only [Lynx.apply_eq, «same_versions_equal:ensures/2», ha, hb, bind, Except.bind, e1, e2, andAlso_ok_boolT]
  cases s1 : semAll a b <;> cases s2 : semAll b a <;> simp only [Bool.and_false, Bool.and_true]
  · rfl
  · rfl
  · rfl
  · rw [eq_code]
    have same : ∀ v, VOK v → allowsG a v = allowsG b v := by
      intro v hv
      cases e : allowsG a v
      · cases f : allowsG b v
        · rfl
        · rw [(semAll_iff a b).mp s1 v hv f] at e; cases e
      · rw [(semAll_iff b a).mp s2 v hv e]
    simp [unique_gm a b va vb same]

end HexSolverLaws
