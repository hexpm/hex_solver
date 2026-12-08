module

public import Lynx
public import HexSolverLaws.DifferenceValid
public import HexSolverLaws.Sorted

@[expose] public section

open Lynx

/-!
`HexSolver.Constraint.union/2` returns valid constraints. `union/1` sorts the
pieces by their minimums, so each piece starts at or above the last piece of
the reduction, which keeps the same minimum when it absorbs a piece. A piece
that neither overlaps nor is adjacent to the last piece is then apart from it.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

/-! ### The order `union/1` sorts with -/

open Elixir.HexSolver in
theorem compare_ver_range (a : VS) (r : RM) :
    Constraint.«compare/2» (CM.ver a).term r.term = .ok (ordAtom (cmpR (pointR a) r)) := by
  obtain ⟨lo, hi, il, ih⟩ := r
  obtain ⟨a1, a2, a3, a4⟩ := a
  rw [Constraint.«compare/2».eq_def]
  hs_maps
  cases lo <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
    simp only [exact_boolT_true, guard_ok_boolT] <;> (try simp only [cmpR, pointR, vc, VS.key]) <;> hs_ord

open Elixir.HexSolver in
theorem compare_pieces (p q : CM) (hp : isPiece p = true) (hq : isPiece q = true) :
    Constraint.«compare/2» p.term q.term = .ok (ordAtom (cmpR (toR p) (toR q))) := by
  cases p <;> simp [isPiece] at hp <;> cases q <;> simp [isPiece] at hq
  · rename_i a b
    rw [Constraint.«compare/2».eq_def]
    hs_maps
    simp only [CM.term, elixir_compare, toR, pointR, cmpR]
    cases vc a b <;> rfl
  · exact compare_ver_range _ _
  · rw [CM.term, compare_version_code, cmpV_single]; rfl
  · exact compare_code _ _

/-- The function value `union/1` sorts with, on two terms. -/
def cmpB (x y : Term) : Bool :=
  match Elixir.HexSolver.Constraint.«-union/1-fun-1-/2» x y with
  | .ok (.atom "true") => true
  | _ => false

theorem cmpB_pieces (p q : CM) (hp : isPiece p = true) (hq : isPiece q = true) :
    Elixir.HexSolver.Constraint.«-union/1-fun-1-/2» p.term q.term =
      .ok (boolT (cmpR (toR p) (toR q) != .gt)) ∧ cmpB p.term q.term = (cmpR (toR p) (toR q) != .gt) := by
  have e : Elixir.HexSolver.Constraint.«-union/1-fun-1-/2» p.term q.term =
      .ok (boolT (cmpR (toR p) (toR q) != .gt)) := by
    rw [Elixir.HexSolver.Constraint.«-union/1-fun-1-/2», compare_pieces p q hp hq]
    cases cmpR (toR p) (toR q) <;> simp [ordAtom, Term.isMember] <;> rfl
  refine ⟨e, ?_⟩
  simp only [cmpB, e]
  cases cmpR (toR p) (toR q) != .gt <;> rfl

theorem cmp_rel : CmpRel cmpFun PieceT cmpB := by
  intro n x y ⟨p, hp, hx⟩ ⟨q, hq, hy⟩
  subst hx hy
  have : (DT n).pure cmpFun #[p.term, q.term] = Elixir.HexSolver.Constraint.«-union/1-fun-1-/2» p.term q.term := by
    cases n <;> rfl
  rw [this, (cmpB_pieces p q hp hq).1, (cmpB_pieces p q hp hq).2]

theorem pre_ord : PreOrd PieceT cmpB := by
  constructor
  · intro x y ⟨p, hp, hx⟩ ⟨q, hq, hy⟩ h
    subst hx hy
    rw [(cmpB_pieces p q hp hq).2] at h
    rw [(cmpB_pieces q p hq hp).2, cmpR_swap]
    revert h
    cases cmpR (toR p) (toR q) <;> simp [Ordering.swap]
  · intro x y z ⟨p, hp, hx⟩ ⟨q, hq, hy⟩ ⟨r, hr, hz⟩ h1 h2
    subst hx hy hz
    rw [(cmpB_pieces p q hp hq).2] at h1
    rw [(cmpB_pieces q r hq hr).2] at h2
    rw [(cmpB_pieces p r hp hr).2]
    have t := cmpR_trans (toR p) (toR q) (toR r) (by simpa using h1) (by simpa using h2)
    rw [t]
    split
    · exact h2
    · rfl

theorem cmpR_loGE (a b : RM) (h : cmpR a b ≠ .gt) : loGE b a = true := by
  obtain ⟨lo, hi, il, ih⟩ := a
  obtain ⟨lo', hi', il', ih'⟩ := b
  hs_keys (okeys lo ++ okeys lo')
  revert h
  cases lo <;> cases lo' <;> cases il <;> cases il' <;> (try simp only [cmpR, loGE]) <;> hs_rank <;> intro h <;>
    hs_omega

/-! ### The reduction of `union/1` -/

/-- The piece a merge makes keeps the minimum of the last piece. -/
theorem merge_lo (p c : CM) (hp : PieceG p) (hc : PieceG c) (m : (anyP p c || adjR (toR p) (toR c)) = true)
    (hlo : loGE (toR c) (toR p) = true) :
    loGE (toR (mergeP p c)) (toR p) = true ∧ loGE (toR p) (toR (mergeP p c)) = true := by
  obtain ⟨pp, ap, vp⟩ := hp
  obtain ⟨pc, ac, vc'⟩ := hc
  cases p <;> simp [isPiece] at pp <;> cases c <;> simp [isPiece] at pc
  · rename_i w x
    have e : vc x w = .eq := by simpa [anyP, adjR, toR, pointR, allowsC] using m
    simp only [mergeP, toR, pointR]
    hs_keys [w.key, x.key]
    revert e
    simp only [loGE]
    hs_rank
    intro e
    hs_omega
  · rename_i w r
    simp only [mergeP]
    by_cases a : allowsR r w = true
    · simp only [a, ite_true]
      refine ⟨hlo, ?_⟩
      obtain ⟨lo, hi, il, ih⟩ := r
      simp only [toR, pointR] at hlo ⊢
      hs_keys (okeys lo ++ okeys hi ++ [w.key])
      revert a
      cases lo <;> cases hi <;> cases il <;> cases ih <;> (try simp only [allowsR, lowOK, highOK, loGE]) <;>
        hs_rank <;> intro a <;> hs_omega
    · have e : exB (bterm r.lo) w.term = true := by
        simp only [anyP, allowsC, a, Bool.false_or, adjR, toR, pointR, Bool.and_eq_true] at m
        exact lo_exB r w ac.2.1 ap m.1
      obtain ⟨y, hy, ey⟩ := lo_some e
      simp only [a, e, Bool.false_eq_true, ite_false, ite_true]
      obtain ⟨lo, hi, il, ih⟩ := r
      simp only at hy
      subst hy
      simp only [toR, pointR]
      hs_keys [y.key, w.key]
      revert ey
      simp only [loGE]
      hs_rank
      intro ey
      hs_omega
  · rename_i l x
    simp only [mergeP]
    by_cases a : allowsR l x = true
    · simp only [a, ite_true]
      exact ⟨loGE_refl _, loGE_refl _⟩
    · simp only [a, Bool.false_eq_true, ite_false]
      by_cases e : exB (bterm l.lo) x.term = true
      · obtain ⟨y, hy, ey⟩ := lo_some e
        simp only [e, ite_true]
        obtain ⟨lo, hi, il, ih⟩ := l
        simp only at hy
        subst hy
        simp only [toR, pointR] at hlo ⊢
        hs_keys [y.key, x.key]
        revert ey hlo
        cases il <;> simp only [loGE] <;> hs_rank <;> intro ey hlo <;> hs_omega
      · simp only [e, Bool.false_eq_true, ite_false]
        obtain ⟨lo, hi, il, ih⟩ := l
        exact ⟨loGE_refl _, loGE_refl _⟩
  · rename_i l r
    simp only [mergeP, toR, unionR] at hlo ⊢
    obtain ⟨lo, hi, il, ih⟩ := l
    obtain ⟨lo', hi', il', ih'⟩ := r
    hs_keys (okeys lo ++ okeys lo')
    revert hlo
    split <;> rename_i hal <;> revert hal <;> cases lo <;> cases lo' <;> cases il <;> cases il' <;>
      (try simp only [alower, loGE]) <;> hs_rank <;> intro hal hlo <;> hs_omega

theorem not_slower_back (l r : RM) (rv : validR r = true) (hlo : loGE r l = true) : slower r l = false := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys lo ++ okeys lo' ++ okeys hi')
  revert rv hlo
  cases lo <;> cases lo' <;> cases hi' <;> cases il <;> cases il' <;> cases ih' <;>
    (try simp only [slower, loGE, validR]) <;> hs_rank <;> intro rv hlo <;> hs_omega

theorem slower_apart (l r : RM) (s : slower l r = true) (nj : adjR l r = false) : apartR l r = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys hi ++ okeys lo')
  revert s nj
  cases hi <;> cases lo' <;> cases ih <;> cases il' <;> (try simp only [slower, adjR, oeqB, apartR]) <;> hs_rank <;>
    intro s nj <;> hs_omega

/-- A piece at or above the last piece that neither overlaps nor is adjacent to it is apart from it. -/
theorem push_apart (p c : CM) (hp : PieceG p) (hc : PieceG c) (hlo : loGE (toR c) (toR p) = true)
    (na : anyP p c = false) (nj : adjR (toR p) (toR c) = false) : apartR (toR p) (toR c) = true := by
  obtain ⟨pp, ap, vp⟩ := hp
  obtain ⟨pc, ac, vc'⟩ := hc
  cases p <;> simp [isPiece] at pp <;> cases c <;> simp [isPiece] at pc
  · rename_i w x
    simp only [anyP, allowsC, toR, pointR] at na hlo ⊢
    hs_keys [w.key, x.key]
    revert na hlo
    simp only [loGE, apartR]
    hs_rank
    intro na hlo
    hs_omega
  · rename_i w r
    obtain ⟨lo, hi, il, ih⟩ := r
    simp only [anyP, allowsC, toR, pointR] at na hlo nj vc' ⊢
    hs_keys (okeys lo ++ okeys hi ++ [w.key])
    revert na hlo nj vc'
    cases lo <;> cases hi <;> cases il <;> cases ih <;>
      (try simp only [allowsR, lowOK, highOK, loGE, adjR, oeqB, apartR, validR]) <;> hs_rank <;>
      intro na hlo nj vc' <;> hs_omega
  · rename_i l x
    obtain ⟨lo, hi, il, ih⟩ := l
    simp only [anyP, toR, pointR] at na hlo nj vp ⊢
    hs_keys (okeys lo ++ okeys hi ++ [x.key])
    revert na hlo nj vp
    cases lo <;> cases hi <;> cases il <;> cases ih <;>
      (try simp only [allowsR, lowOK, highOK, loGE, adjR, oeqB, apartR, validR]) <;> hs_rank <;>
      intro na hlo nj vp <;> hs_omega
  · rename_i l r
    simp only [anyP, anyR, toR] at na hlo nj vc' ⊢
    rw [not_slower_back l r vc' hlo] at na
    exact slower_apart l r (by simpa using na) nj

theorem chainR_append_left : ∀ (a b : List RM), ChainR (a ++ b) → ChainR a
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: y :: a, b, h => ⟨h.1, chainR_append_left (y :: a) b h.2⟩

theorem chainR_end : ∀ (a : List RM) (x y : RM), ChainR (a ++ [x, y]) → apartR x y = true
  | [], _, _, h => h.1
  | [_], _, _, h => h.2.1
  | _ :: b :: a, x, y, h => chainR_end (b :: a) x y h.2

/-- The order of an accumulator after its last piece. -/
theorem chain_last (rest : List CM) (p : CM) (chain : ChainR ((p :: rest).reverse.map toR)) :
    ChainR (rest.reverse.map toR) ∧ ∀ q ∈ rest.head?, apartR (toR q) (toR p) = true := by
  rw [List.reverse_cons, List.map_append] at chain
  refine ⟨chainR_append_left _ _ chain, fun q hq => ?_⟩
  cases rest with
  | nil => simp at hq
  | cons q' rest' =>
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
    subst hq
    rw [List.reverse_cons, List.map_append, List.append_assoc] at chain
    exact chainR_end _ _ _ chain

/-- The reduction of `union/1` on pieces sorted by their minimums keeps its
pieces ordered. -/
theorem fold_valid : ∀ (xs acc : List CM), (∀ c ∈ xs, PieceG c) →
    xs.Pairwise (fun a b => loGE (toR b) (toR a) = true) → (∀ c ∈ acc, PieceG c) →
    ChainR (acc.reverse.map toR) → (∀ p ∈ acc.head?, ∀ x ∈ xs, loGE (toR x) (toR p) = true) →
    (∀ c ∈ xs.foldl uStep acc, PieceG c) ∧ ChainR ((xs.foldl uStep acc).reverse.map toR)
  | [], acc, _, _, ok, chain, _ => ⟨ok, chain⟩
  | x :: xs, acc, hx, sorted, ok, chain, above => by
    rw [List.foldl_cons]
    have px := hx x List.mem_cons_self
    have hxs : ∀ c ∈ xs, PieceG c := fun c hc => hx c (List.mem_cons_of_mem _ hc)
    rw [List.pairwise_cons] at sorted
    match acc, ok, chain, above with
    | [], _, _, _ =>
      exact fold_valid xs [x] hxs sorted.2 (by simpa using px) trivial (fun p hp y hy => by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
        subst hp
        exact sorted.1 y hy)
    | p :: rest, ok, chain, above =>
      have pp := ok p List.mem_cons_self
      have prest : ∀ c ∈ rest, PieceG c := fun c hc => ok c (List.mem_cons_of_mem _ hc)
      have hlo := above p rfl x List.mem_cons_self
      simp only [uStep]
      split
      · rename_i m
        obtain ⟨l1, l2⟩ := merge_lo p x pp px m hlo
        refine fold_valid xs (mergeP p x :: rest) hxs sorted.2 (fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc
          · exact merge_good p x pp px m
          · exact prest c hc) ?_ (fun q hq y hy => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
          subst hq
          exact loGE_trans _ _ _ (above p rfl y (List.mem_cons_of_mem _ hy)) l2)
        obtain ⟨crest, link⟩ := chain_last rest p chain
        apply chain_snoc rest _ crest
        intro q hq
        exact apart_mono (toR q) (toR p) (toR q) _ (link q hq) (hiLE_refl _) l1
      · rename_i m
        simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at m
        refine fold_valid xs (x :: p :: rest) hxs sorted.2 (fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc
          · exact px
          · exact ok c hc) (chain_snoc (p :: rest) x chain (fun q hq => by
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
            subst hq
            exact push_apart p x pp px hlo m.1 m.2)) (fun q hq y hy => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
          subst hq
          exact sorted.1 y hy)

/-! ### `union/1` -/

open Elixir.HexSolver in
/-- `union/1` on a list of constraints returns a valid constraint. -/
theorem union1_valid (gs : List GM) (hv : ∀ g ∈ gs, ValidG g) (m : Nat)
    (hm : 3 * (gs.flatMap flatG).length + 13 ≤ m) :
    ∃ g : GM, Constraint.«union/1» (DT m) (Term.list (gs.map GM.term)) = .ok g.term ∧ ValidO g := by
  have flat := flatten_code m gs hv
  generalize hP : gs.flatMap flatG = P at flat hm
  have good : ∀ c ∈ P, PieceG c := by
    intro c hc
    rw [← hP] at hc
    obtain ⟨g, hg, hcg⟩ := List.mem_flatMap.mp hc
    exact valid_flat g (hv g hg) c hcg
  match P, good, hm, hP, flat with
  | [], _, _, _, flat =>
    refine ⟨.one .empty, ?_, .inl trivial⟩
    simp only [Constraint.«union/1», Constraint.«flatten/1», Elixir.Enum.«flat_map/2», is_list_list, bind,
      Except.bind, pure, Except.pure]
    simp [flat, Erlang.erlang.«==/2»]
  | c :: P', good, hm, hP, flat =>
    have pieces : ∀ x ∈ c :: P', isPiece x = true := fun x hx => (good x hx).1
    have anyq := predicate_any m (c :: P') pieces
    simp only [List.map_cons] at anyq
    cases ha : (c :: P').any isAnyC
    · obtain ⟨out, hs, ae, so⟩ := enum_sort_sorted PieceT cmpB cmp_rel pre_ord ((c :: P').map CM.term)
        (fun t ht => by obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht; exact ⟨d, pieces d hd, rfl⟩) m
        (by simp at hm ⊢; omega)
      obtain ⟨cs, rfl, hcs⟩ := terms_cms out (c :: P') (fun t ht => (ae t).1 ht)
      have gcs : ∀ x ∈ cs, PieceG x := fun x hx => good x (hcs x hx)
      have sorted : cs.Pairwise (fun a b => loGE (toR b) (toR a) = true) := by
        unfold Asc at so
        rw [List.pairwise_map] at so
        refine so.imp_of_mem (fun {a b} ha hb h => ?_)
        rw [(cmpB_pieces a b (gcs a ha).1 (gcs b hb).1).2] at h
        exact cmpR_loGE _ _ (by simpa using h)
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have red := reduce_code m' cs [] gcs (by simp) uStep_good
      simp only [List.map_cons] at hs
      simp only [List.map_nil] at red
      have fl := fold_good cs [] gcs (by simp)
      have fl' := from_list_code (m' + 1) (cs.foldl uStep []).reverse
        (fun x hx => (fl x (List.mem_reverse.mp hx)).2.1)
      rw [List.map_reverse] at fl'
      obtain ⟨-, chain⟩ := fold_valid cs [] gcs sorted (by simp) trivial (by simp)
      refine ⟨fromL (cs.foldl uStep []).reverse, ?_,
        fromL_valid _ (fun x hx => pieceG_outP (fl x (List.mem_reverse.mp hx))) chain⟩
      simp only [Constraint.«union/1», Constraint.«flatten/1», Elixir.Enum.«flat_map/2», is_list_list, bind,
        Except.bind, pure, Except.pure]
      simp only [List.any_cons] at ha
      simp [flat, cons_eq_nil, Elixir.Enum.«any?/2», anyq, ha, Erlang.erlang.«/=/2», hs, Elixir.Enum.«reduce/3»,
        is_list_list, red, reverse_list, fl']
    · refine ⟨.one .any, ?_, .inr rfl⟩
      simp only [Constraint.«union/1», Constraint.«flatten/1», Elixir.Enum.«flat_map/2», is_list_list, bind,
        Except.bind, pure, Except.pure]
      simp only [List.any_cons] at ha
      simp [flat, cons_eq_nil, Elixir.Enum.«any?/2», anyq, ha, Erlang.erlang.«/=/2»]

open Elixir.HexSolver in
theorem union_pair_valid (a b : GM) (ha : ValidG a) (hb : ValidG b) (m : Nat)
    (hm : 3 * ((flatG a).length + (flatG b).length) + 13 ≤ m) :
    ∃ g : GM, Constraint.«union/1» (DT m) (Term.list [a.term, b.term]) = .ok g.term ∧ ValidO g :=
  union1_valid [a, b] (by simp [ha, hb]) m (by simp; omega)

/-! ### `union/2` -/

theorem good_min (r : RM) (x : VS) (hr : goodR r) (e : exB (bterm r.lo) x.term = true) :
    goodR { r with il := true } := by
  obtain ⟨y, hy, -⟩ := lo_some e
  refine ⟨valid_min r hr.1, ?_, hr.2.2.1, hr.2.2.2⟩
  have := hr.2.1
  obtain ⟨lo, hi, il, ih⟩ := r
  simp only at hy
  subst hy
  simpa [canonR] using this

theorem good_max (r : RM) (x : VS) (hr : goodR r) (e : exB (bterm r.hi) x.term = true) :
    goodR { r with ih := true } := by
  obtain ⟨y, hy, -⟩ := hi_some e
  refine ⟨valid_max r hr.1, ?_, hr.2.2.1, hr.2.2.2⟩
  have := hr.2.1
  obtain ⟨lo, hi, il, ih⟩ := r
  simp only at hy
  subst hy
  simpa [canonR] using this

theorem good_unionR (l r : RM) (hl : goodR l) (hr : goodR r) : goodR (unionR l r) := by
  refine ⟨unionR_valid l r hl.1 hr.1, ?_, ?_, ?_⟩
  · have c1 := (canonB_ite (alower l r) l r hl.2.1 hr.2.1).1
    have c2 := (canonB_ite (ahigher l r) l r hl.2.1 hr.2.1).2
    simp only [unionR, canonR_iff, Bool.and_eq_true]
    exact ⟨c1, c2⟩
  · simp only [unionR]; split
    · exact hl.2.2.1
    · exact hr.2.2.1
  · simp only [unionR]; split
    · exact hl.2.2.2
    · exact hr.2.2.2

open Elixir.HexSolver in
/-- `union/2` on two constraints returns a valid constraint, from some call depth on. -/
theorem union_valid_gm (a b : GM) (ha : ValidG a) (hb : ValidG b) :
    ∃ K, ∀ n, ∃ g : GM, Constraint.«union/2» (DT (n + K)) a.term b.term = .ok g.term ∧ ValidO g := by
  refine ⟨3 * ((flatG a).length + (flatG b).length) + 14, fun n => ?_⟩
  have pair := union_pair_valid a b ha hb (n + (3 * ((flatG a).length + (flatG b).length) + 14)) (by omega)
  match a, ha, b, hb with
  | .one .empty, _, b, hb => exact ⟨b, union_empty_code _ _, .inl hb⟩
  | .one .any, ha, _, _ => exact ha.elim
  | .one (.ver x), _, .one .empty, _ =>
    rw [union_ver_empty_code]
    exact pair
  | .one (.ver x), _, .one .any, hb => exact hb.elim
  | .one (.ver x), _, .one (.ver y), hy =>
    rw [union_ver_ver_code]
    by_cases e : allowsC (.ver y) x = true
    · exact ⟨.one (.ver y), by simp [e], .inl hy⟩
    · simp only [e, Bool.false_eq_true, ite_false]
      exact pair
  | .one (.ver x), _, .one (.range r), hr =>
    rw [union_ver_range_code]
    by_cases a : allowsR r x = true
    · exact ⟨.one (.range r), by simp [a], .inl hr⟩
    · have a' : allowsR r x = false := by simpa using a
      by_cases e : exB (bterm r.lo) x.term = true
      · exact ⟨.one (.range { r with il := true }), by simp [a', e] <;> rfl, .inl (good_min r x hr e)⟩
      · by_cases e2 : exB (bterm r.hi) x.term = true
        · exact ⟨.one (.range { r with ih := true }), by simp [a', e, e2] <;> rfl, .inl (good_max r x hr e2)⟩
        · simp only [a', e, e2, Bool.false_eq_true, ite_false]
          exact pair
  | .one (.ver x), _, .union ps, hp =>
    rw [show n + (3 * ((flatG (.one (.ver x))).length + (flatG (.union ps)).length) + 14) =
      (n + (3 * ((flatG (.one (.ver x))).length + (flatG (.union ps)).length) + 13)) + 1 by omega]
    rw [show n + (3 * ((flatG (.one (.ver x))).length + (flatG (.union ps)).length) + 14) =
      (n + (3 * ((flatG (.one (.ver x))).length + (flatG (.union ps)).length) + 13)) + 1 by omega] at pair
    rw [union_ver_union_code]
    by_cases e : anyC ps x = true
    · exact ⟨.union ps, by simp [e], .inl hp⟩
    · simp only [e, Bool.false_eq_true, ite_false]
      exact pair
  | .one (.range l), hl, .one .empty, _ =>
    exact ⟨.one (.range l), union_range_empty_code _ l, .inl hl⟩
  | .one (.range l), _, .one .any, hb => exact hb.elim
  | .one (.range l), hl, .one (.ver x), _ =>
    rw [union_version_code]
    by_cases a : allowsR l x = true
    · exact ⟨.one (.range l), by simp [a], .inl hl⟩
    · have a' : allowsR l x = false := by simpa using a
      by_cases e : exB (bterm l.lo) x.term = true
      · exact ⟨.one (.range { l with il := true }), by simp [a', e] <;> rfl, .inl (good_min l x hl e)⟩
      · by_cases e2 : exB (bterm l.hi) x.term = true
        · exact ⟨.one (.range { l with ih := true }), by simp [a', e, e2] <;> rfl, .inl (good_max l x hl e2)⟩
        · simp only [a', e, e2, Bool.false_eq_true, ite_false]
          exact pair
  | .one (.range l), hl, .one (.range r), hr =>
    rw [union_range_range_code]
    by_cases m : (anyR l r || touchR l r) = true
    · exact ⟨.one (.range (unionR l r)), by simp [m], .inl (good_unionR l r hl hr)⟩
    · simp only [m, Bool.false_eq_true, ite_false]
      exact pair
  | .one (.range l), _, .union ps, _ =>
    rw [union_range_union_code]
    exact pair
  | .union ps, _, b, _ =>
    rw [union_union_code]
    exact pair

theorem union_valid (left right : Term)
    (requires : «union_valid:requires/2» left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_valid:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  simp only [«union_valid:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hl, hr⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨K, hK⟩ := union_valid_gm a b va vb
  refine ⟨K, fun depth hd => ?_⟩
  obtain ⟨g, hg, vg⟩ := hK (depth - K)
  rw [show depth - K + K = depth by omega] at hg
  simp only [Lynx.apply_eq, «union_valid:ensures/2», ha, hb, bind, Except.bind, hg]
  exact valid_ok g vg

end HexSolverLaws
