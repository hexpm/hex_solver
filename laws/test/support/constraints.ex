defmodule HexSolverLaws.Constraints do
  @moduledoc false

  # Builds the constraints the laws range over from plain tuples, and states
  # properties of them, for the laws of every group.

  alias HexSolver.Constraint
  alias HexSolver.Constraints.{Empty, Range, Union}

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

  # Every element of the list is a constraint constraint?/1 accepts.
  def constraints?([]), do: true
  def constraints?([value | rest]), do: constraint?(value) and constraints?(rest)
  def constraints?(_), do: false

  def some_allows?([], _version), do: false

  def some_allows?([piece | rest], version),
    do: Constraint.allows?(constraint(piece), version) or some_allows?(rest, version)

  def constraints([]), do: []
  def constraints([value | rest]), do: [constraint(value) | constraints(rest)]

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
