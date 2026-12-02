defmodule HexSolver.Constraints.RangeLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias HexSolver.Constraints.{Empty, Range, Union}

  laws "range" do
    # The laws build every version and range from their fields, so string
    # parsing, the field access errors of non-maps, and unions are never reached.
    cutoff &Elixir.Version.Parser.parse_version/1
    cutoff &Elixir.Version.InvalidVersionError.exception/1
    cutoff &:elixir_erl_pass.no_parens_remote/2
    cutoff &HexSolver.Constraints.Union.intersect/2
    cutoff &Enum.any?/2
    cutoff &Enum.all?/2
    # Range.union/2 builds the result itself when the ranges overlap or touch, or
    # when the range allows the version or has it as a bound; the laws require one
    # of those, and Util.union/1 handles the rest.
    cutoff &HexSolver.Constraints.Util.union/1
    # Range.difference/2 of a range and a union is never reached.
    cutoff &Enum.reduce_while/3
    cutoff &Enum.reverse/1
    cutoff &HexSolver.Constraint.difference/2
    termination_suffix &HexSolver.Constraints.Version.compare/2, ~LEAN"partial_fixpoint"
    # Range.compare/2 calls itself on the first range of a union, and the laws
    # only compare ranges.
    termination_suffix &HexSolver.Constraints.Range.compare/2, ~LEAN"partial_fixpoint"

    prelude "range/prelude"
    postlude "range/postlude"

    law intersect_allows(left, right, version),
      requires: range?(left) and range?(right) and version?(version),
      expects:
        member?(Range.intersect(range(left), range(right)), version(version)) ==
          (Range.allows?(range(left), version(version)) and
             Range.allows?(range(right), version(version))),
      proof: ~LEAN"""
      exact HexSolverLaws.intersect_allows left right version requires
      """

    law allows_any_intersect(left, right),
      requires: range?(left) and range?(right),
      expects:
        Range.allows_any?(range(left), range(right)) ==
          not match?(%Empty{}, Range.intersect(range(left), range(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_any_intersect left right requires
      """

    law allows_all_sound(left, right, version),
      requires: range?(left) and range?(right) and version?(version),
      expects:
        not (Range.allows_all?(range(left), range(right)) and
               Range.allows?(range(right), version(version))) or
          Range.allows?(range(left), version(version)),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_all_sound left right version requires
      """

    law allows_all_intersect(left, right),
      requires: range?(left) and range?(right) and canonical?(left) and canonical?(right),
      expects:
        Range.allows_all?(range(left), range(right)) ==
          (Range.intersect(range(left), range(right)) == Range.normalize(range(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_all_intersect left right requires
      """

    law union_range_allows(left, right, version),
      requires:
        range?(left) and range?(right) and version?(version) and
          (Range.allows_any?(range(left), range(right)) or
             edges_touch?(range(left), range(right))),
      expects:
        member?(Range.union(range(left), range(right)), version(version)) ==
          (Range.allows?(range(left), version(version)) or
             Range.allows?(range(right), version(version))),
      proof: ~LEAN"""
      exact HexSolverLaws.union_range_allows left right version requires
      """

    law union_version_allows(left, right, version),
      requires:
        range?(left) and version?(right) and version?(version) and
          (Range.allows?(range(left), version(right)) or edge?(range(left), version(right))),
      expects:
        member?(Range.union(range(left), version(right)), version(version)) ==
          (Range.allows?(range(left), version(version)) or
             Version.compare(version(version), version(right)) == :eq),
      proof: ~LEAN"""
      exact HexSolverLaws.union_version_allows left right version requires
      """

    law union_range_valid(left, right),
      requires:
        range?(left) and range?(right) and
          (Range.allows_any?(range(left), range(right)) or
             edges_touch?(range(left), range(right))),
      expects: Range.valid?(Range.union(range(left), range(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.union_range_valid left right requires
      """

    law union_version_valid(left, right),
      requires:
        range?(left) and version?(right) and
          (Range.allows?(range(left), version(right)) or edge?(range(left), version(right))),
      expects: Range.valid?(Range.union(range(left), version(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.union_version_valid left right requires
      """

    law difference_range_allows(left, right, version),
      requires: range?(left) and range?(right) and version?(version),
      expects:
        member?(Range.difference(range(left), range(right)), version(version)) ==
          (Range.allows?(range(left), version(version)) and
             not Range.allows?(range(right), version(version))),
      proof: ~LEAN"""
      exact HexSolverLaws.difference_range_allows left right version requires
      """

    law difference_version_allows(left, right, version),
      requires: range?(left) and version?(right) and version?(version),
      expects:
        member?(Range.difference(range(left), version(right)), version(version)) ==
          (Range.allows?(range(left), version(version)) and
             Version.compare(version(version), version(right)) != :eq),
      proof: ~LEAN"""
      exact HexSolverLaws.difference_version_allows left right version requires
      """

    law difference_range_valid(left, right),
      requires: range?(left) and range?(right),
      expects: valid_parts?(Range.difference(range(left), range(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.difference_range_valid left right requires
      """

    law compare_swap(left, right),
      requires: range?(left) and range?(right),
      expects:
        Range.compare(range(left), range(right)) ==
          opposite(Range.compare(range(right), range(left))),
      proof: ~LEAN"""
      exact HexSolverLaws.compare_swap left right requires
      """

    law compare_trans(first, second, third),
      requires: range?(first) and range?(second) and range?(third),
      expects:
        not (Range.compare(range(first), range(second)) != :gt and
               Range.compare(range(second), range(third)) != :gt) or
          Range.compare(range(first), range(third)) ==
            if(Range.compare(range(first), range(second)) == :eq,
              do: Range.compare(range(second), range(third)),
              else: :lt
            ),
      proof: ~LEAN"""
      exact HexSolverLaws.compare_trans first second third requires
      """

    law strictly_lower_sound(left, right, low, high),
      requires: range?(left) and range?(right) and version?(low) and version?(high),
      expects:
        not (Range.strictly_lower?(range(left), range(right)) and
               Range.allows?(range(left), version(low)) and
               Range.allows?(range(right), version(high))) or
          Version.compare(version(low), version(high)) == :lt,
      proof: ~LEAN"""
      exact HexSolverLaws.strictly_lower_sound left right low high requires
      """

    law allows_any_symmetric(left, right),
      requires: range?(left) and range?(right),
      expects:
        Range.allows_any?(range(left), range(right)) ==
          Range.allows_any?(range(right), range(left)),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_any_symmetric left right requires
      """

    law compare_range_version(left, right),
      requires: range?(left) and version?(right),
      expects:
        Range.compare(range(left), version(right)) ==
          Range.compare(range(left), range({right, right, true, true})),
      proof: ~LEAN"""
      exact HexSolverLaws.compare_range_version left right requires
      """

    # The clauses with a version return false when the version is an exclusive
    # bound of the range, as strictly_lower?(< 1.0.0, 1.0.0) does, so they only
    # imply the result for the range of that single version.
    law strictly_lower_range_version(left, right),
      requires: range?(left) and version?(right),
      expects:
        not Range.strictly_lower?(range(left), version(right)) or
          Range.strictly_lower?(range(left), range({right, right, true, true})),
      proof: ~LEAN"""
      exact HexSolverLaws.strictly_lower_range_version left right requires
      """

    law strictly_lower_version_range(left, right),
      requires: version?(left) and range?(right),
      expects:
        not Range.strictly_lower?(version(left), range(right)) or
          Range.strictly_lower?(range({left, left, true, true}), range(right)),
      proof: ~LEAN"""
      exact HexSolverLaws.strictly_lower_version_range left right requires
      """
  end

  def opposite(:lt), do: :gt
  def opposite(:eq), do: :eq
  def opposite(:gt), do: :lt

  # Constraint.allows?/2 without the protocol, since Lynx rejects the module
  # cycle Range -> Constraint -> Range that Range.difference/2 adds.
  def member?(%Union{ranges: [first, second]}, version),
    do: part_member?(first, version) or part_member?(second, version)

  def member?(constraint, version), do: part_member?(constraint, version)

  defp part_member?(%Empty{} = empty, version), do: Empty.allows?(empty, version)

  defp part_member?(%Version{} = other, version),
    do: HexSolver.Constraints.Version.allows?(other, version)

  defp part_member?(%Range{} = range, version), do: Range.allows?(range, version)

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

  # The private Range.edges_touch?/2.
  def edges_touch?(left, right) do
    (left.max != nil and left.max == right.min and (left.include_max or right.include_min)) or
      (left.min != nil and left.min == right.max and (left.include_min or right.include_max))
  end

  # Range.union/2 matches the bounds with pinned patterns, which compare exactly.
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

  # A missing bound is never inclusive in the ranges hex_solver builds.
  def canonical?({min, max, include_min, include_max}),
    do: (min != nil or not include_min) and (max != nil or not include_max)

  defp bound?(nil), do: true
  defp bound?(version), do: version?(version)

  defp pre?([]), do: true
  defp pre?([id | rest]), do: (non_neg_integer?(id) or is_binary(id)) and pre?(rest)
  defp pre?(_), do: false

  defp non_neg_integer?(value), do: is_integer(value) and value >= 0
end
