defmodule HexSolver.Constraint do
  @moduledoc false

  import Kernel, except: [to_string: 1]

  alias HexSolver.Constraints.{Empty, Range, Union}

  def any?(%Empty{}), do: false

  def any?(%Version{}), do: false

  def any?(%Range{min: nil, max: nil}), do: true
  def any?(%Range{}), do: false

  def any?(%Union{}), do: false

  def empty?(%Empty{}), do: true

  def empty?(%Version{}), do: false

  def empty?(%Range{}), do: false

  def empty?(%Union{}), do: false

  def allows?(%Empty{}, %Version{}), do: false

  def allows?(%Version{} = left, %Version{} = right), do: left == right

  def allows?(%Range{} = range, %Elixir.Version{} = version) do
    compare_min = version_compare(range.min, version)

    if compare_min == :lt or (compare_min == :eq and range.include_min) do
      compare_max = version_compare(version, range.max)
      compare_max == :lt or (compare_max == :eq and range.include_max)
    else
      false
    end
  end

  def allows?(%Union{ranges: ranges}, %Elixir.Version{} = version) do
    any_allows?(ranges, version)
  end

  def allows_any?(%Empty{}, constraint), do: empty?(constraint)

  def allows_any?(%Version{}, %Empty{}), do: false
  def allows_any?(%Version{} = left, right), do: allows?(right, left)

  def allows_any?(%Range{}, %Empty{}), do: false
  def allows_any?(%Range{} = range, %Elixir.Version{} = version), do: allows?(range, version)

  def allows_any?(%Range{} = left, %Range{} = right) do
    not strictly_lower?(right, left) and not strictly_higher?(right, left)
  end

  def allows_any?(%Range{} = range, %Union{ranges: ranges}) do
    allows_any_of?(range, ranges)
  end

  def allows_any?(%Union{}, %Empty{}), do: false

  def allows_any?(%Union{} = left, right) do
    do_allows_any?(to_ranges(left), to_ranges(right))
  end

  def allows_all?(%Empty{}, constraint), do: empty?(constraint)

  def allows_all?(%Version{}, %Empty{}) do
    true
  end

  def allows_all?(%Version{} = left, %Version{} = right) do
    left == right
  end

  def allows_all?(%Version{}, %Range{min: nil}) do
    false
  end

  def allows_all?(%Version{}, %Range{max: nil}) do
    false
  end

  def allows_all?(%Version{} = version, %Range{
        min: min,
        max: max,
        include_min: true,
        include_max: true
      }) do
    version == min and version == max
  end

  def allows_all?(%Version{}, %Range{}) do
    false
  end

  def allows_all?(%Version{} = version, %Union{ranges: ranges}) do
    allows_all_of?(version, ranges)
  end

  def allows_all?(%Range{}, %Empty{}), do: true
  def allows_all?(%Range{} = range, %Elixir.Version{} = version), do: allows?(range, version)

  def allows_all?(%Range{} = left, %Range{} = right) do
    not allows_lower?(right, left) and not allows_higher?(right, left)
  end

  def allows_all?(%Range{} = range, %Union{ranges: ranges}) do
    allows_all_of?(range, ranges)
  end

  def allows_all?(%Union{ranges: left}, %Union{ranges: right}) do
    do_allows_all?(left, right)
  end

  def allows_all?(%Union{ranges: left}, right) do
    do_allows_all?(left, [right])
  end

  def difference(%Empty{}, _constraint), do: %Empty{}

  def difference(%Version{} = version, constraint) do
    if allows?(constraint, version), do: %Empty{}, else: version
  end

  def difference(%Range{} = range, %Empty{}) do
    range
  end

  def difference(%Range{} = range, %Elixir.Version{} = version) do
    cond do
      not allows?(range, version) ->
        range

      range.min == version ->
        %{range | include_min: false}

      range.max == version ->
        %{range | include_max: false}

      true ->
        %Union{
          ranges: [
            %{range | max: version, include_max: false},
            %{range | min: version, include_min: false}
          ]
        }
    end
  end

  def difference(%Range{} = left, %Range{} = right) do
    if allows_any?(left, right) do
      before_range =
        cond do
          not allows_lower?(left, right) ->
            nil

          left.min == right.min ->
            true = left.include_min and not right.include_min
            true = left.min != nil
            left.min

          true ->
            %Range{
              min: left.min,
              max: right.min,
              include_min: left.include_min,
              include_max: not right.include_min
            }
        end

      after_range =
        cond do
          not allows_higher?(left, right) ->
            nil

          left.max == right.max ->
            true = left.include_max and not right.include_max
            true = left.max != nil
            left.max

          true ->
            %Range{
              min: right.max,
              max: left.max,
              include_min: not right.include_max,
              include_max: left.include_max
            }
        end

      cond do
        before_range == nil and after_range == nil -> %Empty{}
        before_range == nil -> after_range
        after_range == nil -> before_range
        true -> %Union{ranges: [before_range, after_range]}
      end
    else
      left
    end
  end

  def difference(%Range{} = range, %Union{} = union) do
    {range, ranges} = difference_union_ranges(union.ranges, {range, []})

    case ranges do
      %Empty{} -> %Empty{}
      [] -> range
      _ -> %Union{ranges: :lists.reverse([range | ranges])}
    end
  end

  def difference(%Union{} = left, right) do
    do_difference(to_ranges(left), to_ranges(right), [])
  end

  def intersect(%Empty{}, _constraint), do: %Empty{}

  def intersect(%Version{} = version, constraint) do
    if allows?(constraint, version), do: version, else: %Empty{}
  end

  def intersect(%Range{}, %Empty{}) do
    %Empty{}
  end

  def intersect(%Range{} = range, %Elixir.Version{} = version) do
    if allows?(range, version) do
      version
    else
      %Empty{}
    end
  end

  def intersect(%Range{} = left, %Range{} = right) do
    if strictly_lower?(left, right) or strictly_lower?(right, left) do
      %Empty{}
    else
      {intersect_min, intersect_include_min} =
        if allows_lower?(left, right) do
          {right.min, right.include_min}
        else
          {left.min, left.include_min}
        end

      {intersect_max, intersect_include_max} =
        if allows_higher?(left, right) do
          {right.max, right.include_max}
        else
          {left.max, left.include_max}
        end

      cond do
        intersect_min == nil and intersect_max == nil ->
          # Open range
          %Range{}

        intersect_min == intersect_max ->
          # There must be overlap since we already checked none of
          # the ranges are strictly lower
          true = intersect_include_min and intersect_include_max
          intersect_min

        true ->
          %Range{
            min: intersect_min,
            max: intersect_max,
            include_min: intersect_include_min,
            include_max: intersect_include_max
          }
      end
    end
  end

  def intersect(%Range{} = range, %Union{} = union) do
    intersect(union, range)
  end

  def intersect(%Union{} = left, right) do
    do_intersect(to_ranges(left), to_ranges(right), [])
  end

  def union(%Empty{}, constraint), do: constraint

  def union(%Version{} = version, constraint) do
    if allows?(constraint, version) do
      constraint
    else
      case constraint do
        %Range{min: ^version} = range -> %{range | include_min: true}
        %Range{max: ^version} = range -> %{range | include_max: true}
        _ -> union([version, constraint])
      end
    end
  end

  def union(%Range{} = range, %Empty{}) do
    range
  end

  def union(%Range{} = range, %Elixir.Version{} = version) do
    if allows?(range, version) do
      range
    else
      case range do
        %Range{min: ^version} -> %{range | include_min: true}
        %Range{max: ^version} -> %{range | include_max: true}
        _ -> union([range, version])
      end
    end
  end

  def union(%Range{} = left, %Range{} = right) do
    if not edges_touch?(left, right) and not allows_any?(left, right) do
      union([left, right])
    else
      min = if allows_lower?(left, right), do: left, else: right
      max = if allows_higher?(left, right), do: left, else: right

      %Range{
        min: min.min,
        max: max.max,
        include_min: min.include_min,
        include_max: max.include_max
      }
    end
  end

  def union(%Range{} = range, %Union{} = union) do
    union([range, union])
  end

  def union(%Union{} = left, right) do
    union([left, right])
  end

  def union(list) do
    list = flatten(list)

    cond do
      list == [] ->
        %Empty{}

      any_any?(list) ->
        %Range{}

      true ->
        list
        |> sort_constraints([])
        |> union_sorted([])
        |> :lists.reverse()
        |> from_list()
    end
  end

  def compare(%Version{} = left, %Version{} = right) do
    Version.compare(left, right)
  end

  def compare(%Version{} = version, %Range{min: min, include_min: include_min}) do
    if min == nil do
      :gt
    else
      case Version.compare(version, min) do
        :eq when include_min -> :eq
        :eq -> :lt
        :lt -> :lt
        :gt -> :gt
      end
    end
  end

  def compare(%Version{} = version, %Union{ranges: [range | _]}) do
    compare(version, range)
  end

  def compare(%Range{min: min, include_min: include_min}, %Elixir.Version{} = version) do
    if min == nil do
      :lt
    else
      case Version.compare(min, version) do
        :eq when include_min -> :eq
        :eq -> :gt
        :lt -> :lt
        :gt -> :gt
      end
    end
  end

  def compare(%Range{} = left, %Range{} = right) do
    cond do
      left.min == nil and right.min == nil ->
        :eq

      left.min == nil ->
        :lt

      right.min == nil ->
        :gt

      true ->
        left_include_min = left.include_min
        right_include_min = right.include_min

        case Version.compare(left.min, right.min) do
          :eq when left_include_min == right_include_min -> :eq
          :eq when left_include_min -> :lt
          :eq when right_include_min -> :gt
          :lt -> :lt
          :gt -> :gt
        end
    end
  end

  def compare(%Range{} = left, %Union{ranges: [right | _]}) do
    compare(left, right)
  end

  def compare(%Union{ranges: [range | _]}, right) do
    compare(range, right)
  end

  def to_requirement(%Empty{}) do
    "< 0.0.0-0"
  end

  def to_requirement(%Version{} = version) do
    Kernel.to_string(version)
  end

  def to_requirement(%Range{min: nil, max: nil}) do
    ">= 0.0.0-0"
  end

  def to_requirement(%Range{} = range) do
    to_string(range)
  end

  def to_requirement(%Union{ranges: ranges}) do
    Enum.map_join(ranges, " or ", &to_requirement/1)
  end

  def to_string(%Empty{}) do
    "empty"
  end

  def to_string(%Version{} = version) do
    Kernel.to_string(version)
  end

  def to_string(%Range{min: nil, max: nil}) do
    "any"
  end

  def to_string(%Range{min: version, max: version, include_min: true, include_max: true}) do
    Kernel.to_string(version)
  end

  def to_string(%Range{
        min: %Elixir.Version{major: min_major, minor: min_minor, patch: 0, pre: pre},
        max: %Elixir.Version{major: max_major, minor: 0, patch: 0, pre: [0]},
        include_min: true,
        include_max: false
      })
      when min_major + 1 == max_major do
    "~> #{min_major}.#{min_minor}#{pre_to_string(pre)}"
  end

  def to_string(%Range{
        min: %Elixir.Version{major: min_major, minor: min_minor, patch: min_patch, pre: pre},
        max: %Elixir.Version{major: max_major, minor: max_minor, patch: 0, pre: [0]},
        include_min: true,
        include_max: false
      })
      when min_major == max_major and min_minor + 1 == max_minor do
    "~> #{min_major}.#{min_minor}.#{min_patch}#{pre_to_string(pre)}"
  end

  def to_string(%Range{min: min, max: max, include_min: include_min, include_max: include_max}) do
    min_string = if min, do: ">#{include(include_min)} #{min}"
    max_string = if max, do: "<#{include(include_max)} #{max}"

    if min_string && max_string do
      "#{min_string} and #{max_string}"
    else
      min_string || max_string
    end
  end

  def to_string(%Union{ranges: ranges}) do
    Enum.map_join(ranges, " or ", &to_string/1)
  end

  def valid?(%Range{min: min, max: max, include_min: include_min, include_max: include_max}) do
    case version_compare(min, max) do
      :lt -> true
      :eq -> include_min and include_max
      :gt -> false
    end
  end

  def allows_lower?(%Range{} = left, %Range{} = right) do
    cond do
      left.min == nil ->
        right.min != nil

      right.min == nil ->
        false

      true ->
        case Version.compare(left.min, right.min) do
          :lt -> true
          :gt -> false
          :eq -> left.include_min and not right.include_min
        end
    end
  end

  def allows_higher?(%Range{} = left, %Range{} = right) do
    cond do
      left.max == nil ->
        right.max != nil

      right.max == nil ->
        false

      true ->
        case Version.compare(left.max, right.max) do
          :lt -> false
          :gt -> true
          :eq -> left.include_max and not right.include_max
        end
    end
  end

  def strictly_lower?(%Elixir.Version{} = left, %Elixir.Version{} = right) do
    Version.compare(left, right) == :lt
  end

  def strictly_lower?(%Range{} = range, %Elixir.Version{} = version) do
    range.max != nil and Version.compare(range.max, version) == :lt
  end

  def strictly_lower?(%Elixir.Version{} = version, %Range{} = range) do
    range.min != nil and Version.compare(version, range.min) == :lt
  end

  def strictly_lower?(%Range{} = left, %Range{} = right) do
    if left.max == nil or right.min == nil do
      false
    else
      case Version.compare(left.max, right.min) do
        :lt -> true
        :gt -> false
        :eq -> not left.include_max or not right.include_min
      end
    end
  end

  def strictly_higher?(left, right) do
    strictly_lower?(right, left)
  end

  def single_version?(%Range{min: min, max: max, include_min: true, include_max: true}) do
    min == max
  end

  def single_version?(%Range{}) do
    false
  end

  def normalize(%Range{min: version, max: version, include_min: true, include_max: true}),
    do: version

  def normalize(%Range{} = range), do: range
  def normalize(%Elixir.Version{} = version), do: version

  def min(left, right) do
    case compare(left, right) do
      :lt -> left
      :eq -> left
      :gt -> right
    end
  end

  def max(left, right) do
    case compare(left, right) do
      :lt -> right
      :eq -> left
      :gt -> left
    end
  end

  def to_range(%Version{} = version) do
    %Range{min: version, max: version, include_min: true, include_max: true}
  end

  def to_range(%Range{} = range) do
    range
  end

  def prioritize(%Version{} = left, %Version{} = right) do
    do_prioritize(left, right) == :gt
  end

  def any(), do: %Range{}

  def from_list([]), do: %Empty{}
  def from_list([single]), do: normalize(single)
  def from_list(acc), do: %Union{ranges: normalize_all(acc)}

  @doc """
  Returns `true` if `left` is immediately next to, but not overlapping, `right`.

  Assumes `left` is lower than `right`.
  """
  def adjacent?(left, right) do
    left = to_range(left)
    right = to_range(right)

    left.max == right.min and
      ((left.include_max and not right.include_min) or
         (not left.include_max and right.include_min))
  end

  def from_bounds(%Elixir.Version{} = lower, %Elixir.Version{} = upper) do
    case Version.compare(lower, upper) do
      :eq -> lower
      :lt -> %Range{min: lower, max: upper, include_min: true, include_max: true}
    end
  end

  def from_bounds(%Elixir.Version{} = lower, nil), do: %Range{min: lower, include_min: true}
  def from_bounds(nil, %Elixir.Version{} = upper), do: %Range{max: upper, include_max: true}
  def from_bounds(nil, nil), do: %Range{}

  defp any_allows?([], _version), do: false

  defp any_allows?([range | ranges], version),
    do: allows?(range, version) or any_allows?(ranges, version)

  defp allows_any_of?(_constraint, []), do: false

  defp allows_any_of?(constraint, [range | ranges]),
    do: allows_any?(constraint, range) or allows_any_of?(constraint, ranges)

  defp allows_all_of?(_constraint, []), do: true

  defp allows_all_of?(constraint, [range | ranges]),
    do: allows_all?(constraint, range) and allows_all_of?(constraint, ranges)

  # We can recurse left and right together since they are
  # sorted on minimum version
  defp do_allows_all?([left | lefts], [right | rights]) do
    if allows_all?(left, right) do
      do_allows_all?([left | lefts], rights)
    else
      do_allows_all?(lefts, [right | rights])
    end
  end

  defp do_allows_all?(_lefts, []), do: true
  defp do_allows_all?([], _rights), do: false

  # We can recurse left and right together since they are
  # sorted on minimum version
  defp do_allows_any?([left | lefts], [right | rights]) do
    cond do
      allows_any?(left, right) ->
        true

      # Move forward with the range with the lower max value
      allows_higher?(right, left) ->
        do_allows_any?(lefts, [right | rights])

      true ->
        do_allows_any?([left | lefts], rights)
    end
  end

  defp do_allows_any?(_lefts, _rights), do: false

  defp difference_union_ranges([], {range, acc}), do: {range, acc}

  defp difference_union_ranges([union_range | union_ranges], {range, acc}) do
    cond do
      strictly_lower?(union_range, range) ->
        difference_union_ranges(union_ranges, {range, acc})

      strictly_higher?(union_range, range) ->
        {range, acc}

      true ->
        case difference(range, union_range) do
          %Empty{} ->
            {range, %Empty{}}

          %Union{ranges: [first, last]} ->
            difference_union_ranges(union_ranges, {last, [first | acc]})

          constraint ->
            difference_union_ranges(union_ranges, {constraint, acc})
        end
    end
  end

  defp do_difference(lefts, [], acc) do
    # If there are no more "right" ranges, none of the rest needs to
    # be subtracted and can be added as-is
    from_list(:lists.reverse(acc) ++ lefts)
  end

  defp do_difference([], _rights, acc) do
    from_list(:lists.reverse(acc))
  end

  defp do_difference([left | lefts], [right | rights], acc) do
    cond do
      strictly_lower?(right, left) ->
        do_difference([left | lefts], rights, acc)

      strictly_higher?(right, left) ->
        do_difference(lefts, [right | rights], [left | acc])

      true ->
        # Left and right overlaps
        case maybe_to_range(difference(left, right)) do
          %Union{ranges: [first, last]} ->
            # If right splits left in half, we only need to check future ranges
            # against the latter half
            do_difference([last | lefts], rights, [first | acc])

          %Range{} = range ->
            # Move the constraint with the lower max value forward. Ensures
            # we keep both lists in sync as much as possible and that large
            # ranges have a chance to subtract or be subtracted of multiple
            # small ranges
            if allows_higher?(range, right) do
              do_difference([range | lefts], rights, acc)
            else
              do_difference(lefts, [right | rights], [range | acc])
            end

          %Empty{} ->
            do_difference(lefts, [right | rights], acc)
        end
    end
  end

  defp do_intersect([left | lefts], [right | rights], acc) do
    acc =
      case intersect(left, right) do
        %Empty{} -> acc
        intersection -> [intersection | acc]
      end

    if allows_higher?(right, left) do
      do_intersect(lefts, [right | rights], acc)
    else
      do_intersect([left | lefts], rights, acc)
    end
  end

  defp do_intersect(_lefts, [], acc), do: from_list(:lists.reverse(acc))
  defp do_intersect([], _rights, acc), do: from_list(:lists.reverse(acc))

  defp to_ranges(%Empty{}), do: []
  defp to_ranges(%Elixir.Version{} = version), do: [to_range(version)]
  defp to_ranges(%Range{} = range), do: [range]
  defp to_ranges(%Union{ranges: ranges}), do: to_range_all(ranges)

  defp to_range_all([]), do: []

  defp to_range_all([constraint | constraints]),
    do: [to_range(constraint) | to_range_all(constraints)]

  defp maybe_to_range(%Elixir.Version{} = version), do: to_range(version)
  defp maybe_to_range(other), do: other

  defp edges_touch?(left, right) do
    (left.max != nil and left.max == right.min and (left.include_max or right.include_min)) or
      (left.min != nil and left.min == right.max and (left.include_min or right.include_max))
  end

  defp version_compare(nil, _right), do: :lt
  defp version_compare(_left, nil), do: :lt
  defp version_compare(left, right), do: Version.compare(left, right)

  defp pre_to_string([]), do: ""
  defp pre_to_string(pre), do: "-" <> Enum.join(pre, ".")

  defp include(true), do: "="
  defp include(false), do: ""

  defp do_prioritize(left, right) do
    cond do
      left.pre != [] and right.pre == [] -> :lt
      left.pre == [] and right.pre != [] -> :gt
      true -> Version.compare(left, right)
    end
  end

  defp normalize_all([]), do: []

  defp normalize_all([constraint | constraints]),
    do: [normalize(constraint) | normalize_all(constraints)]

  defp flatten([]), do: []
  defp flatten([%Union{ranges: ranges} | list]), do: ranges ++ flatten(list)
  defp flatten([%Empty{} | list]), do: flatten(list)
  defp flatten([other | list]), do: [other | flatten(list)]

  defp any_any?([]), do: false
  defp any_any?([constraint | constraints]), do: any?(constraint) or any_any?(constraints)

  # Stable insertion sort: each constraint goes after every constraint that
  # compares lower than or equal to it
  defp sort_constraints([], sorted), do: sorted

  defp sort_constraints([constraint | constraints], sorted),
    do: sort_constraints(constraints, insert_sorted(sorted, constraint))

  defp insert_sorted([], constraint), do: [constraint]

  defp insert_sorted([first | rest] = sorted, constraint) do
    if compare(first, constraint) in [:lt, :eq] do
      [first | insert_sorted(rest, constraint)]
    else
      [constraint | sorted]
    end
  end

  defp union_sorted([], acc), do: acc
  defp union_sorted([constraint | constraints], []), do: union_sorted(constraints, [constraint])

  defp union_sorted([constraint | constraints], [previous | rest] = acc) do
    if not allows_any?(previous, constraint) and not adjacent?(previous, constraint) do
      union_sorted(constraints, [constraint | acc])
    else
      # Merge this constraint with previous, but only if they touch
      union_sorted(constraints, [union(previous, constraint) | rest])
    end
  end
end
