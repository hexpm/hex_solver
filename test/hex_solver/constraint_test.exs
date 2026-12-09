defmodule HexSolver.ConstraintTest do
  use HexSolver.Case, async: true
  use ExUnitProperties

  alias HexSolver.{Constraint, Requirement, UnsatisfiableRequirementError}
  alias HexSolver.Constraints.{Empty, Range, Union}

  defp always_lt([left, right | rest]) do
    assert Constraint.compare(left, right) == :lt
    always_lt([right | rest])
  end

  defp always_lt([_constraint]) do
    :ok
  end

  describe "allows_any?/2" do
    property "commutative" do
      check all left <- constraint(),
                not Constraint.empty?(left),
                right <- constraint(),
                not Constraint.empty?(right) do
        assert Constraint.allows_any?(left, right) == Constraint.allows_any?(right, left)
      end
    end
  end

  describe "compare/2" do
    property "ordered" do
      check all left <- constraint(),
                not Constraint.empty?(left),
                right <- constraint(),
                not Constraint.empty?(right) do
        if Constraint.compare(left, right) == :eq do
          assert Constraint.compare(right, left) == :eq
        else
          assert Constraint.compare(left, right) != Constraint.compare(right, left)
        end
      end
    end
  end

  describe "difference/2" do
    property "allows?/2" do
      check all left <- constraint(),
                right <- constraint(),
                version <- version() do
        difference = Constraint.difference(left, right)

        if Constraint.allows?(left, version) and not Constraint.allows?(right, version) do
          assert Constraint.allows?(difference, version)
        else
          refute Constraint.allows?(difference, version)
        end
      end
    end

    property "allows_any?/2" do
      check all left <- constraint(),
                right <- constraint(),
                constraint <- constraint(),
                not Constraint.empty?(constraint) do
        difference = Constraint.difference(left, right)

        if not Constraint.allows_any?(left, constraint) and
             Constraint.allows_any?(right, constraint) do
          refute Constraint.allows_any?(difference, constraint)
        end
      end
    end

    property "allows_all?/2" do
      check all left <- constraint(),
                right <- constraint(),
                constraint <- constraint() do
        difference = Constraint.difference(left, right)

        if not Constraint.allows_all?(left, constraint) and
             Constraint.allows_all?(right, constraint) do
          refute Constraint.allows_all?(difference, constraint)
        end
      end
    end
  end

  describe "intersect/2" do
    property "allows?/2" do
      check all left <- constraint(),
                right <- constraint(),
                version <- version() do
        intersection = Constraint.intersect(left, right)

        if Constraint.allows?(left, version) and Constraint.allows?(right, version) do
          assert Constraint.allows?(intersection, version)
        else
          refute Constraint.allows?(intersection, version)
        end
      end
    end

    property "allows_any?/2" do
      check all left <- constraint(),
                right <- constraint(),
                constraint <- constraint() do
        intersection = Constraint.intersect(left, right)

        if not Constraint.allows_any?(left, constraint) and
             not Constraint.allows_any?(right, constraint) and
             not Constraint.empty?(intersection) do
          refute Constraint.allows_any?(intersection, constraint)
        end
      end
    end

    property "allows_all?/2" do
      check all left <- constraint(),
                right <- constraint(),
                constraint <- constraint() do
        intersection = Constraint.intersect(left, right)

        if Constraint.allows_all?(left, constraint) and Constraint.allows_all?(right, constraint) do
          assert Constraint.allows_all?(intersection, constraint)
        else
          refute Constraint.allows_all?(intersection, constraint)
        end
      end
    end
  end

  describe "union/2" do
    property "orders unions" do
      check all left <- constraint(),
                right <- constraint() do
        case Constraint.union(left, right) do
          %Union{ranges: ranges} -> always_lt(ranges)
          _ -> :ok
        end
      end
    end

    property "allows?/2" do
      check all left <- constraint(),
                right <- constraint(),
                version <- version() do
        union = Constraint.union(left, right)

        if Constraint.allows?(left, version) or Constraint.allows?(right, version) do
          assert Constraint.allows?(union, version)
        else
          refute Constraint.allows?(union, version)
        end
      end
    end

    property "allows_any?/2" do
      check all left <- constraint(),
                right <- constraint(),
                constraint <- constraint(),
                not Constraint.empty?(constraint) do
        union = Constraint.union(left, right)

        if Constraint.allows_any?(left, constraint) or Constraint.allows_any?(right, constraint) do
          assert Constraint.allows_any?(union, constraint)
        else
          refute Constraint.allows_any?(union, constraint)
        end
      end
    end

    property "allows_all?/2" do
      check all left <- constraint(),
                right <- constraint(),
                constraint <- constraint() do
        union = Constraint.union(left, right)

        if Constraint.allows_all?(left, constraint) or Constraint.allows_all?(right, constraint) do
          assert Constraint.allows_all?(union, constraint)
        end
      end
    end
  end

  describe "canonical form" do
    test "predecessor/1" do
      assert Range.predecessor(v("1.0.1-0")) == v("1.0.0")
      assert Range.predecessor(v("1.0.0-alpha.0")) == v("1.0.0-alpha")
      assert Range.predecessor(v("1.0.0-1.0")) == v("1.0.0-1")
      assert Range.predecessor(v("1.0.0-0.0")) == v("1.0.0-0")
      assert Range.predecessor(v("1.0.0-0a.0")) == v("1.0.0-0a")
      assert Range.predecessor(v("1.0.0-alpha.0.0")) == v("1.0.0-alpha.0")

      assert Range.predecessor(v("0.0.0-0")) == nil
      assert Range.predecessor(v("1.0.0-0")) == nil
      assert Range.predecessor(v("1.1.0-0")) == nil
      assert Range.predecessor(v("1.0.0")) == nil
      assert Range.predecessor(v("1.0.0-1")) == nil
      assert Range.predecessor(v("1.0.0-0a")) == nil
      assert Range.predecessor(v("1.0.0-alpha")) == nil
      assert Range.predecessor(v("1.0.0-alpha.1")) == nil
    end

    test "predecessor/1 returns the version immediately before" do
      pres = ~w(0 1 0.0 0.1 1.0 0a 0a.0 - -.0 alpha alpha.0 alpha.0.0 alpha.1 alpha.- alpha.beta)

      versions =
        for major <- 0..1,
            minor <- 0..1,
            patch <- 0..2,
            pre <- ["" | Enum.map(pres, &"-#{&1}")],
            do: v("#{major}.#{minor}.#{patch}#{pre}")

      for version <- versions, predecessor = Range.predecessor(version) do
        assert predecessor in versions
        assert Version.compare(predecessor, version) == :lt

        refute Enum.any?(versions, fn between ->
                 Version.compare(predecessor, between) == :lt and
                   Version.compare(between, version) == :lt
               end)
      end
    end

    test "a requirement that allows no version is unsatisfiable" do
      message =
        ~s(requirement "> 1.0.0 and < 1.0.1-0" is unsatisfiable because ) <>
          ~s("> 1.0.0" and "< 1.0.1-0" are disjoint)

      assert_raise UnsatisfiableRequirementError, message, fn ->
        Requirement.to_constraint!("> 1.0.0 and < 1.0.1-0")
      end

      assert Requirement.to_constraint("> 1.0.0-alpha and < 1.0.0-alpha.0") == :error

      assert Requirement.to_constraint!("< 1.0.1-0 or < 0.0.0-0") == %Range{
               max: v("1.0.0"),
               include_max: true
             }
    end

    test "a bound is written with the predecessor of its version" do
      assert Requirement.to_constraint!(">= 1.0.1-0") == Requirement.to_constraint!("> 1.0.0")
      assert Requirement.to_constraint!(">= 1.0.1-0") == %Range{min: v("1.0.0")}
      assert Requirement.to_constraint!("< 1.0.1-0") == Requirement.to_constraint!("<= 1.0.0")

      assert Requirement.to_constraint!(">= 1.0.0-alpha.0") ==
               Requirement.to_constraint!("> 1.0.0-alpha")

      assert Constraint.allows_all?(
               Requirement.to_constraint!(">= 1.0.1-0"),
               Requirement.to_constraint!("> 1.0.0")
             )

      assert Constraint.difference(
               Requirement.to_constraint!("> 1.0.0"),
               Requirement.to_constraint!(">= 1.0.1-0")
             ) == %Empty{}
    end

    test "a bound next to a version names the version unless its pre-release ends in a string" do
      for requirement <- [
            "~> 1.7.0-rc.0",
            ">= 1.7.0-rc.0",
            "< 1.7.0-rc.0",
            "> 1.7.0-rc.1",
            "<= 1.7.0-rc.1",
            "> 1.0.0",
            "<= 1.0.0"
          ] do
        assert Constraint.to_string(Requirement.to_constraint!(requirement)) == requirement
      end

      for {requirement, expected} <- [
            {"> 1.7.0-rc", ">= 1.7.0-rc.0"},
            {"<= 1.7.0-rc", "< 1.7.0-rc.0"},
            {">= 1.0.1-0", "> 1.0.0"},
            {">= 1.7.0-rc.1.0", "> 1.7.0-rc.1"},
            {"< 1.0.1-0", "<= 1.0.0"}
          ] do
        assert Constraint.to_string(Requirement.to_constraint!(requirement)) == expected
      end
    end

    test "a constraint that allows a single version is the version" do
      assert Constraint.difference(
               Requirement.to_constraint!(">= 1.0.0"),
               Requirement.to_constraint!(">= 1.0.1-0")
             ) == v("1.0.0")

      assert Requirement.to_constraint!("> 1.0.0 and <= 1.0.1-0") == v("1.0.1-0")
      assert Requirement.to_constraint!(">= 1.0.0 and < 1.0.1-0") == v("1.0.0")
      assert Requirement.to_constraint!("<= 0.0.0-0") == v("0.0.0-0")
      assert Requirement.to_constraint!(">= 1.7.0-rc and < 1.7.0-rc.0") == v("1.7.0-rc")
      assert Requirement.to_constraint!("> 1.7.0-rc.1 and <= 1.7.0-rc.1.0") == v("1.7.0-rc.1.0")

      assert Constraint.difference(
               Requirement.to_constraint!(">= 1.0.0 and <= 1.0.1-0"),
               v("1.0.1-0")
             ) == v("1.0.0")
    end

    test "union merges versions next to each other" do
      range = Requirement.to_constraint!(">= 1.0.0 and <= 1.0.1-0")

      assert range == %Range{
               min: v("1.0.0"),
               max: v("1.0.1-0"),
               include_min: true,
               include_max: true
             }

      assert Constraint.union(v("1.0.0"), v("1.0.1-0")) == range
      assert Constraint.union(v("1.0.1-0"), v("1.0.0")) == range
      assert Constraint.union([v("1.0.0"), v("1.0.1-0")]) == range

      assert Constraint.union(v("1.0.0-alpha"), v("1.0.0-alpha.0")) ==
               Requirement.to_constraint!(">= 1.0.0-alpha and <= 1.0.0-alpha.0")

      below = Requirement.to_constraint!("<= 1.0.0")
      expected = %Range{max: v("1.0.1-0"), include_max: true}
      assert Constraint.union(below, v("1.0.1-0")) == expected
      assert Constraint.union(v("1.0.1-0"), below) == expected
      assert Requirement.to_constraint!("<= 1.0.0 or 1.0.1-0") == expected

      assert Constraint.union(
               Requirement.to_constraint!("> 1.0.1-0"),
               v("1.0.1-0")
             ) == %Range{min: v("1.0.0")}

      assert Constraint.union(
               Requirement.to_constraint!("0.0.0 or 1.0.1-0"),
               Requirement.to_constraint!("> 1.0.1-0")
             ) == %Union{ranges: [v("0.0.0"), %Range{min: v("1.0.0")}]}
    end

    test "a range from the minimum version has no lower bound" do
      range = %Range{min: v("0.0.0-0"), include_min: true}
      assert Range.normalize(range) == %Range{}
      assert Constraint.any?(Range.normalize(range))
      assert Range.normalize(%Range{max: v("0.0.0-0")}) == %Empty{}
      assert Range.normalize(%Range{max: v("0.0.0-0"), include_max: true}) == v("0.0.0-0")
    end

    property "union/2, intersect/2 and difference/2 return canonical constraints" do
      check all left <- canonical_constraint(),
                right <- canonical_constraint(),
                max_runs: 1000 do
        for result <- results(left, right) do
          assert result == canonical(result)
        end
      end
    end

    property "constraints that allow the same versions are equal" do
      check all left <- canonical_constraint(),
                right <- canonical_constraint(),
                versions <- list_of(version(), max_length: 3),
                max_runs: 1000 do
        constraints = [left, right | results(left, right)]

        for first <- constraints, second <- constraints do
          sample = sample_versions([first, second]) ++ versions

          if Enum.map(sample, &Constraint.allows?(first, &1)) ==
               Enum.map(sample, &Constraint.allows?(second, &1)) do
            assert first == second
          end
        end
      end
    end
  end

  property "constraint requirements round-trip" do
    check all constraint <- constraint() do
      requirement = Constraint.to_requirement(constraint)

      assert {:ok, _requirement} = Version.parse_requirement(requirement)
      assert HexSolver.parse_constraint!(requirement) == constraint
    end
  end

  defp canonical_constraint() do
    StreamData.frequency([{1, constraint()}, {3, successor_constraint()}])
  end

  defp results(left, right) do
    [
      Constraint.union(left, right),
      Constraint.union(right, left),
      Constraint.intersect(left, right),
      Constraint.intersect(right, left),
      Constraint.difference(left, right),
      Constraint.difference(right, left),
      Constraint.union(Constraint.difference(left, right), Constraint.difference(right, left)),
      Constraint.difference(Constraint.union(left, right), Constraint.intersect(left, right)),
      Constraint.union(Constraint.intersect(left, right), Constraint.difference(left, right))
    ]
  end

  # Every bound of the constraints, the versions immediately before and after
  # them and a few others. Two constraints that allow different versions
  # differ on a bound or the version immediately after it.
  defp sample_versions(constraints) do
    bounds =
      Enum.flat_map(constraints, fn constraint ->
        Enum.flat_map(bounds(constraint), fn {min, _, max, _} ->
          Enum.reject([min, max], &is_nil/1)
        end)
      end)

    others = Enum.map(["0.0.0-0", "0.0.0", "1.0.0", "2.0.0-0", "10.0.0"], &v/1)
    predecessors = bounds |> Enum.map(&predecessor/1) |> Enum.reject(&is_nil/1)
    Enum.uniq(bounds ++ predecessors ++ Enum.map(bounds, &successor/1) ++ others)
  end

  # Recomputes the canonical form of a constraint from its bounds
  defp canonical(constraint) do
    constraint
    |> bounds()
    |> Enum.map(&canonical_bounds/1)
    |> Enum.reject(&empty_bounds?/1)
    |> Enum.sort(&lower_first?/2)
    |> merge_bounds()
    |> Enum.map(&from_bounds/1)
    |> case do
      [] -> %Empty{}
      [single] -> single
      ranges -> %Union{ranges: ranges}
    end
  end

  defp bounds(%Empty{}), do: []
  defp bounds(%Version{} = version), do: [{version, true, version, true}]

  defp bounds(%Range{} = range),
    do: [{range.min, range.include_min, range.max, range.include_max}]

  defp bounds(%Union{ranges: ranges}), do: Enum.flat_map(ranges, &bounds/1)

  defp canonical_bounds({min, include_min, max, include_max}) do
    {min, include_min} =
      cond do
        min == nil -> {nil, false}
        include_min and min == v("0.0.0-0") -> {nil, false}
        include_min and names_predecessor?(min) -> {predecessor(min), false}
        not include_min and string_pre?(min) -> {successor(min), true}
        true -> {min, include_min}
      end

    cond do
      max == nil -> {min, include_min, nil, false}
      not include_max and max == v("0.0.0-0") -> :empty
      not include_max and names_predecessor?(max) -> {min, include_min, predecessor(max), true}
      include_max and string_pre?(max) -> {min, include_min, successor(max), false}
      true -> {min, include_min, max, include_max}
    end
  end

  defp empty_bounds?(:empty), do: true
  defp empty_bounds?({nil, _, _, _}), do: false
  defp empty_bounds?({_, _, nil, _}), do: false

  defp empty_bounds?({min, include_min, max, include_max}) do
    case Version.compare(min, max) do
      :lt -> false
      :eq -> not (include_min and include_max)
      :gt -> true
    end
  end

  defp lower_first?({nil, _, _, _}, _right), do: true
  defp lower_first?(_left, {nil, _, _, _}), do: false

  defp lower_first?({left, left_include, _, _}, {right, right_include, _, _}) do
    case Version.compare(left, right) do
      :lt -> true
      :eq -> left_include or not right_include
      :gt -> false
    end
  end

  # Merges sorted bounds that overlap or have no version between them
  defp merge_bounds(bounds) do
    bounds
    |> Enum.reduce([], fn
      bound, [previous | acc] ->
        if touches?(previous, bound) do
          [merge(previous, bound) | acc]
        else
          [bound, previous | acc]
        end

      bound, [] ->
        [bound]
    end)
    |> Enum.reverse()
  end

  defp merge({min, include_min, left_max, left_include}, {_, _, right_max, right_include}) do
    {max, include_max} = higher_max({left_max, left_include}, {right_max, right_include})
    {min, include_min, max, include_max}
  end

  defp touches?({_, _, nil, _}, _right), do: true
  defp touches?(_left, {nil, _, _, _}), do: true

  defp touches?({_, _, max, include_max}, {min, include_min, _, _}) do
    case Version.compare(max, min) do
      :gt -> true
      :eq -> include_max or include_min
      :lt -> false
    end
  end

  defp higher_max({nil, _}, _right), do: {nil, false}
  defp higher_max(_left, {nil, _}), do: {nil, false}

  defp higher_max({left, left_include}, {right, right_include}) do
    case Version.compare(left, right) do
      :lt -> {right, right_include}
      :eq -> {left, left_include or right_include}
      :gt -> {left, left_include}
    end
  end

  defp from_bounds({min, include_min, max, include_max}) do
    cond do
      min == nil and max == v("0.0.0-0") -> max
      min != nil and max != nil and Version.compare(min, max) == :eq -> max
      not include_min and include_max and min != nil and predecessor(max) == min -> max
      include_min and not include_max and max != nil and predecessor(max) == min -> min
      true -> %Range{min: min, max: max, include_min: include_min, include_max: include_max}
    end
  end

  # A bound between a version and the one immediately after it names the
  # later version when the pre-release of the earlier ends in a string
  defp names_predecessor?(version) do
    predecessor = predecessor(version)
    predecessor != nil and not string_pre?(predecessor)
  end

  defp string_pre?(version), do: version.pre != [] and is_binary(List.last(version.pre))

  defp predecessor(%Version{pre: [0], patch: patch} = version) when patch > 0,
    do: %{version | patch: patch - 1, pre: []}

  defp predecessor(%Version{pre: [_, _ | _] = pre} = version) do
    if List.last(pre) == 0, do: %{version | pre: Enum.drop(pre, -1)}, else: nil
  end

  defp predecessor(%Version{}), do: nil

  defp successor(%Version{pre: []} = version), do: %{version | patch: version.patch + 1, pre: [0]}
  defp successor(%Version{pre: pre} = version), do: %{version | pre: pre ++ [0]}
end
