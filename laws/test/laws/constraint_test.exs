defmodule HexSolver.ConstraintLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 300_000

  alias HexSolver.Constraint
  alias HexSolver.Constraints.{Empty, Range, Union}

  laws "constraint" do
    # The laws build every version and range from their fields, so string
    # parsing is never reached.
    cutoff &Elixir.Version.Parser.parse_version/1
    cutoff &Elixir.Version.InvalidVersionError.exception/1
    # The constraint functions only enumerate lists.
    cutoff_impls Enumerable, except: [List]
    # Lean can't show that these recursions terminate.
    termination_suffix &:lists.seq_loop/4, ~LEAN"partial_fixpoint"
    termination_suffix &:lists.mergel/2, ~LEAN"partial_fixpoint"
    termination_suffix &:lists.rmergel/2, ~LEAN"partial_fixpoint"
    termination_suffix &HexSolver.Constraint.compare/2, ~LEAN"partial_fixpoint"
    termination_suffix &HexSolver.Constraint.allows_any?/2, ~LEAN"partial_fixpoint"
    termination_suffix &HexSolver.Constraint.do_allows_any?/2, ~LEAN"partial_fixpoint"

    prelude "constraint/prelude"
    postlude "constraint/postlude"

    law intersect_allows(left, right, version),
      requires: range?(left) and range?(right) and version?(version),
      ensures:
        Constraint.allows?(Constraint.intersect(range(left), range(right)), version(version)) ==
          (Constraint.allows?(range(left), version(version)) and
             Constraint.allows?(range(right), version(version))),
      proof: ~LEAN"""
      exact HexSolverLaws.intersect_allows left right version requires
      """

    law allows_any_intersect(left, right),
      requires: range?(left) and range?(right) and canonical?(left) and canonical?(right),
      ensures:
        Constraint.allows_any?(range(left), range(right)) ==
          not match?(%Empty{}, Constraint.intersect(range(left), range(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_any_intersect left right requires
      """

    law allows_all_sound(left, right, version),
      requires: range?(left) and range?(right) and version?(version),
      ensures:
        not (Constraint.allows_all?(range(left), range(right)) and
               Constraint.allows?(range(right), version(version))) or
          Constraint.allows?(range(left), version(version)),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_all_sound left right version requires
      """

    law allows_all_intersect(left, right),
      requires: range?(left) and range?(right) and canonical?(left) and canonical?(right),
      ensures:
        Constraint.allows_all?(range(left), range(right)) ==
          (Constraint.intersect(range(left), range(right)) == Range.normalize(range(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_all_intersect left right requires
      """

    law union_range_allows(left, right, version),
      requires:
        range?(left) and range?(right) and version?(version) and
          (Constraint.allows_any?(range(left), range(right)) or
             edges_touch?(range(left), range(right))),
      ensures:
        Constraint.allows?(Constraint.union(range(left), range(right)), version(version)) ==
          (Constraint.allows?(range(left), version(version)) or
             Constraint.allows?(range(right), version(version))),
      proof: ~LEAN"""
      exact HexSolverLaws.union_range_allows left right version requires
      """

    law union_version_allows(left, right, version),
      requires:
        range?(left) and version?(right) and version?(version) and
          (Constraint.allows?(range(left), version(right)) or edge?(range(left), version(right))),
      ensures:
        Constraint.allows?(Constraint.union(range(left), version(right)), version(version)) ==
          (Constraint.allows?(range(left), version(version)) or
             Version.compare(version(version), version(right)) == :eq),
      proof: ~LEAN"""
      exact HexSolverLaws.union_version_allows left right version requires
      """

    law union_range_valid(left, right),
      requires:
        range?(left) and range?(right) and
          (Constraint.allows_any?(range(left), range(right)) or
             edges_touch?(range(left), range(right))),
      ensures: Range.valid?(Constraint.union(range(left), range(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.union_range_valid left right requires
      """

    law union_version_valid(left, right),
      requires:
        range?(left) and canonical?(left) and version?(right) and
          (Constraint.allows?(range(left), version(right)) or edge?(range(left), version(right))),
      ensures: Range.valid?(Constraint.union(range(left), version(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.union_version_valid left right requires
      """

    law difference_range_allows(left, right, version),
      requires: range?(left) and range?(right) and version?(version),
      ensures:
        Constraint.allows?(Constraint.difference(range(left), range(right)), version(version)) ==
          (Constraint.allows?(range(left), version(version)) and
             not Constraint.allows?(range(right), version(version))),
      proof: ~LEAN"""
      exact HexSolverLaws.difference_range_allows left right version requires
      """

    law difference_version_allows(left, right, version),
      requires: range?(left) and version?(right) and version?(version),
      ensures:
        Constraint.allows?(Constraint.difference(range(left), version(right)), version(version)) ==
          (Constraint.allows?(range(left), version(version)) and
             Version.compare(version(version), version(right)) != :eq),
      proof: ~LEAN"""
      exact HexSolverLaws.difference_version_allows left right version requires
      """

    law difference_range_valid(left, right),
      requires: range?(left) and range?(right) and canonical?(right),
      ensures: valid_parts?(Constraint.difference(range(left), range(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.difference_range_valid left right requires
      """

    law compare_swap(left, right),
      requires: range?(left) and range?(right),
      ensures:
        Constraint.compare(range(left), range(right)) ==
          opposite(Constraint.compare(range(right), range(left))),
      proof: ~LEAN"""
      exact HexSolverLaws.compare_swap left right requires
      """

    law compare_trans(first, second, third),
      requires: range?(first) and range?(second) and range?(third),
      ensures:
        not (Constraint.compare(range(first), range(second)) != :gt and
               Constraint.compare(range(second), range(third)) != :gt) or
          Constraint.compare(range(first), range(third)) ==
            if(Constraint.compare(range(first), range(second)) == :eq,
              do: Constraint.compare(range(second), range(third)),
              else: :lt
            ),
      proof: ~LEAN"""
      exact HexSolverLaws.compare_trans first second third requires
      """

    law strictly_lower_sound(left, right, low, high),
      requires: range?(left) and range?(right) and version?(low) and version?(high),
      ensures:
        not (Range.strictly_lower?(range(left), range(right)) and
               Constraint.allows?(range(left), version(low)) and
               Constraint.allows?(range(right), version(high))) or
          Version.compare(version(low), version(high)) == :lt,
      proof: ~LEAN"""
      exact HexSolverLaws.strictly_lower_sound left right low high requires
      """

    law allows_any_symmetric(left, right),
      requires: range?(left) and range?(right),
      ensures:
        Constraint.allows_any?(range(left), range(right)) ==
          Constraint.allows_any?(range(right), range(left)),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_any_symmetric left right requires
      """

    law compare_range_version(left, right),
      requires: range?(left) and version?(right),
      ensures:
        Constraint.compare(range(left), version(right)) ==
          Constraint.compare(range(left), range({right, right, true, true})),
      proof: ~LEAN"""
      exact HexSolverLaws.compare_range_version left right requires
      """

    # The clauses with a version return false when the version is an exclusive
    # bound of the range, as strictly_lower?(< 1.0.0, 1.0.0) does, so they only
    # imply the result for the range of that single version.
    law strictly_lower_range_version(left, right),
      requires: range?(left) and version?(right),
      ensures:
        not Range.strictly_lower?(range(left), version(right)) or
          Range.strictly_lower?(range(left), range({right, right, true, true})),
      proof: ~LEAN"""
      exact HexSolverLaws.strictly_lower_range_version left right requires
      """

    law strictly_lower_version_range(left, right),
      requires: version?(left) and range?(right),
      ensures:
        not Range.strictly_lower?(version(left), range(right)) or
          Range.strictly_lower?(range({left, left, true, true}), range(right)),
      proof: ~LEAN"""
      exact HexSolverLaws.strictly_lower_version_range left right requires
      """

    law union_pieces_allows(pieces, version),
      requires: constraint?({:union, pieces}) and version?(version),
      ensures:
        Constraint.allows?(constraint({:union, pieces}), version(version)) ==
          some_allows?(pieces, version(version)),
      proof: ~LEAN"""
      exact HexSolverLaws.union_pieces_allows pieces version requires
      """

    law intersect_allows_any(left, right, version),
      requires: constraint?(left) and constraint?(right) and version?(version),
      ensures:
        Constraint.allows?(
          Constraint.intersect(constraint(left), constraint(right)),
          version(version)
        ) ==
          (Constraint.allows?(constraint(left), version(version)) and
             Constraint.allows?(constraint(right), version(version))),
      proof: ~LEAN"""
      exact HexSolverLaws.intersect_allows_any left right version requires
      """

    law difference_allows_any(left, right, version),
      requires: constraint?(left) and constraint?(right) and version?(version),
      ensures:
        Constraint.allows?(
          Constraint.difference(constraint(left), constraint(right)),
          version(version)
        ) ==
          (Constraint.allows?(constraint(left), version(version)) and
             not Constraint.allows?(constraint(right), version(version))),
      proof: ~LEAN"""
      exact HexSolverLaws.difference_allows_any left right version requires
      """

    law union_allows_any(left, right, version),
      requires: constraint?(left) and constraint?(right) and version?(version),
      ensures:
        Constraint.allows?(
          Constraint.union(constraint(left), constraint(right)),
          version(version)
        ) ==
          (Constraint.allows?(constraint(left), version(version)) or
             Constraint.allows?(constraint(right), version(version))),
      proof: ~LEAN"""
      exact HexSolverLaws.union_allows_any left right version requires
      """

    law intersect_valid(left, right),
      requires: constraint?(left) and constraint?(right),
      ensures: valid?(Constraint.intersect(constraint(left), constraint(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.intersect_valid left right requires
      """

    law difference_valid(left, right),
      requires: constraint?(left) and constraint?(right),
      ensures: valid?(Constraint.difference(constraint(left), constraint(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.difference_valid left right requires
      """

    law union_valid(left, right),
      requires: constraint?(left) and constraint?(right),
      ensures: valid?(Constraint.union(constraint(left), constraint(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.union_valid left right requires
      """

    law allows_all_difference(left, right),
      requires: constraint?(left) and constraint?(right),
      ensures:
        Constraint.allows_all?(constraint(left), constraint(right)) ==
          match?(%Empty{}, Constraint.difference(constraint(right), constraint(left))),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_all_difference left right requires
      """

    law allows_any_intersection(left, right),
      requires:
        constraint?(left) and constraint?(right) and not (left == :empty and right == :empty),
      ensures:
        Constraint.allows_any?(constraint(left), constraint(right)) ==
          not match?(%Empty{}, Constraint.intersect(constraint(left), constraint(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_any_intersection left right requires
      """

    law allows_all_versions(left, right, version),
      requires: constraint?(left) and constraint?(right) and version?(version),
      ensures:
        not (Constraint.allows_all?(constraint(left), constraint(right)) and
               Constraint.allows?(constraint(right), version(version))) or
          Constraint.allows?(constraint(left), version(version)),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_all_versions left right version requires
      """

    law allows_all_witness(left, right),
      requires: constraint?(left) and constraint?(right),
      ensures:
        Constraint.allows_all?(constraint(left), constraint(right)) or
          (Constraint.allows?(
             constraint(right),
             witness(Constraint.difference(constraint(right), constraint(left)))
           ) and
             not Constraint.allows?(
               constraint(left),
               witness(Constraint.difference(constraint(right), constraint(left)))
             )),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_all_witness left right requires
      """

    law allows_any_witness(left, right),
      requires:
        constraint?(left) and constraint?(right) and not (left == :empty and right == :empty),
      ensures:
        not Constraint.allows_any?(constraint(left), constraint(right)) or
          (Constraint.allows?(
             constraint(left),
             witness(Constraint.intersect(constraint(left), constraint(right)))
           ) and
             Constraint.allows?(
               constraint(right),
               witness(Constraint.intersect(constraint(left), constraint(right)))
             )),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_any_witness left right requires
      """

    law allows_any_versions(left, right, version),
      requires: constraint?(left) and constraint?(right) and version?(version),
      ensures:
        not (Constraint.allows?(constraint(left), version(version)) and
               Constraint.allows?(constraint(right), version(version))) or
          Constraint.allows_any?(constraint(left), constraint(right)),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_any_versions left right version requires
      """

    law empty_witness(value),
      requires: constraint?(value),
      ensures:
        Constraint.empty?(constraint(value)) or
          Constraint.allows?(constraint(value), witness(constraint(value))),
      proof: ~LEAN"""
      exact HexSolverLaws.empty_witness value requires
      """

    law any_gap(value),
      requires: constraint?(value),
      ensures:
        Constraint.any?(constraint(value)) or
          not Constraint.allows?(constraint(value), gap(constraint(value))),
      proof: ~LEAN"""
      exact HexSolverLaws.any_gap value requires
      """

    law same_versions_equal(left, right),
      requires: constraint?(left) and constraint?(right),
      ensures:
        not (Constraint.allows_all?(constraint(left), constraint(right)) and
               Constraint.allows_all?(constraint(right), constraint(left))) or
          constraint(left) == constraint(right),
      proof: ~LEAN"""
      exact HexSolverLaws.same_versions_equal left right requires
      """

    law compare_swap_constraints(left, right),
      requires: constraint?(left) and constraint?(right) and left != :empty and right != :empty,
      ensures:
        Constraint.compare(constraint(left), constraint(right)) ==
          opposite(Constraint.compare(constraint(right), constraint(left))),
      proof: ~LEAN"""
      exact HexSolverLaws.compare_swap_constraints left right requires
      """

    law compare_trans_constraints(first, second, third),
      requires:
        constraint?(first) and constraint?(second) and constraint?(third) and first != :empty and
          second != :empty and third != :empty,
      ensures:
        not (Constraint.compare(constraint(first), constraint(second)) != :gt and
               Constraint.compare(constraint(second), constraint(third)) != :gt) or
          Constraint.compare(constraint(first), constraint(third)) ==
            if(Constraint.compare(constraint(first), constraint(second)) == :eq,
              do: Constraint.compare(constraint(second), constraint(third)),
              else: :lt
            ),
      proof: ~LEAN"""
      exact HexSolverLaws.compare_trans_constraints first second third requires
      """
  end

  # The constraints hex_solver builds: empty, a version, a range in the
  # canonical form of Range.normalize/1, or a union of at least two versions
  # and such ranges. No piece of a union allows any version, and each piece is
  # strictly lower than the next and not adjacent to it.
  def constraint?(:empty), do: true
  def constraint?({:version, version}), do: version?(version)
  def constraint?({:range, range}), do: range?(range) and canonical?(range)
  def constraint?({:union, [_, _ | _] = pieces}), do: pieces?(pieces)
  def constraint?(_), do: false

  defp pieces?([piece]), do: piece?(piece)

  defp pieces?([piece | [next | _] = rest]),
    do: piece?(piece) and pieces?(rest) and apart?(constraint(piece), constraint(next))

  defp piece?({:version, version}), do: version?(version)

  defp piece?({:range, {min, max, _, _} = range}),
    do: range?(range) and canonical?(range) and (min != nil or max != nil)

  defp piece?(_), do: false

  defp apart?(left, right),
    do: Range.strictly_lower?(left, right) and not Constraint.adjacent?(left, right)

  # The structs of the constraints constraint?/1 accepts: empty, a version, a
  # range in the canonical form of Range.normalize/1, or a union of at least
  # two versions and such ranges, none allowing any version, each strictly
  # lower than the next and not adjacent to it.
  def valid?(%Empty{}), do: true
  def valid?(%Version{}), do: true
  def valid?(%Range{} = range), do: valid_range?(range)
  def valid?(%Union{ranges: [_, _ | _] = ranges}), do: valid_pieces?(ranges)
  def valid?(_), do: false

  defp valid_pieces?([piece]), do: valid_piece?(piece)

  defp valid_pieces?([piece | [next | _] = rest]),
    do: valid_piece?(piece) and valid_pieces?(rest) and apart?(piece, next)

  defp valid_piece?(%Version{}), do: true

  defp valid_piece?(%Range{min: min, max: max} = range),
    do: valid_range?(range) and (min != nil or max != nil)

  defp valid_piece?(_), do: false

  defp valid_range?(range), do: Range.normalize(range) == range

  def constraint(:empty), do: %Empty{}
  def constraint({:version, version}), do: version(version)
  def constraint({:range, range}), do: range(range)
  def constraint({:union, pieces}), do: %Union{ranges: constraints(pieces)}

  def some_allows?([], _version), do: false

  def some_allows?([piece | rest], version),
    do: Constraint.allows?(constraint(piece), version) or some_allows?(rest, version)

  defp constraints([]), do: []
  defp constraints([piece | rest]), do: [constraint(piece) | constraints(rest)]

  # The smallest version a constraint allows, when it allows any: the
  # smallest version of its first piece.
  def witness(%Union{ranges: [first | _]}), do: piece_witness(first)
  def witness(constraint), do: piece_witness(constraint)

  defp piece_witness(%Version{} = version), do: version
  defp piece_witness(%Range{min: nil}), do: minimum(0)
  defp piece_witness(%Range{min: min, include_min: true}), do: min
  defp piece_witness(%Range{min: min}), do: next(min)
  defp piece_witness(_), do: minimum(0)

  # 0.0.0-0, built from a variable so that Lynx gives the struct its keys in
  # the same order as the versions version/1 builds.
  defp minimum(zero), do: %Version{major: zero, minor: zero, patch: zero, pre: [zero]}

  # A version a constraint doesn't allow, when there is one: the smallest
  # version above its first piece, or below the constraint.
  def gap(%Union{ranges: [first | _]}), do: gap_after(first)
  def gap(%Version{} = version), do: next(version)
  def gap(%Range{min: nil} = range), do: gap_after(range)
  def gap(%Range{min: min, include_min: false}), do: min
  def gap(_), do: minimum(0)

  defp gap_after(%Version{} = version), do: next(version)
  defp gap_after(%Range{max: max, include_max: false}), do: max
  defp gap_after(%Range{max: max}), do: next(max)

  # The smallest version above a version.
  defp next(%Version{major: major, minor: minor, patch: patch, pre: []}),
    do: %Version{major: major, minor: minor, patch: patch + 1, pre: [0]}

  defp next(%Version{major: major, minor: minor, patch: patch, pre: pre}),
    do: %Version{major: major, minor: minor, patch: patch, pre: pre ++ [0]}

  def opposite(:lt), do: :gt
  def opposite(:eq), do: :eq
  def opposite(:gt), do: :lt

  # Every range is valid, and the parts of a union are ordered and disjoint.
  def valid_parts?(%Union{ranges: [first, second]}),
    do: valid_part?(first) and valid_part?(second) and Range.strictly_lower?(first, second)

  def valid_parts?(constraint), do: valid_part?(constraint)

  defp valid_part?(%Range{} = range), do: Range.valid?(range)
  defp valid_part?(_), do: true

  def version({major, minor, patch, pre}),
    do: %Version{major: major, minor: minor, patch: patch, pre: pre}

  def range({min, max, include_min, include_max}),
    do: %Range{
      min: bound(min),
      max: bound(max),
      include_min: include_min,
      include_max: include_max
    }

  defp bound(nil), do: nil
  defp bound(version), do: version(version)

  # The private Constraint.edges_touch?/2.
  def edges_touch?(left, right) do
    (left.max != nil and left.max == right.min and (left.include_max or right.include_min)) or
      (left.min != nil and left.min == right.max and (left.include_min or right.include_max))
  end

  # Constraint.union/2 matches the bounds with pinned patterns, which compare exactly.
  def edge?(range, version), do: range.min === version or range.max === version

  def version?({major, minor, patch, pre}),
    do:
      non_neg_integer?(major) and non_neg_integer?(minor) and non_neg_integer?(patch) and
        pre?(pre)

  def version?(_), do: false

  def range?({min, max, include_min, include_max} = range),
    do:
      bound?(min) and bound?(max) and is_boolean(include_min) and is_boolean(include_max) and
        Range.valid?(range(range))

  def range?(_), do: false

  # The ranges hex_solver builds are in the canonical form of Range.normalize/1.
  def canonical?(range), do: Range.normalize(range(range)) == range(range)

  defp bound?(nil), do: true
  defp bound?(version), do: version?(version)

  defp pre?([]), do: true
  defp pre?([id | rest]), do: (non_neg_integer?(id) or is_binary(id)) and pre?(rest)
  defp pre?(_), do: false

  defp non_neg_integer?(value), do: is_integer(value) and value >= 0
end
