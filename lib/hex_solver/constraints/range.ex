defmodule HexSolver.Constraints.Range do
  @moduledoc false

  alias HexSolver.Constraints.{Empty, Range}

  # %Range{min: nil, max: nil} allows any version.
  #
  # normalize/1 returns the canonical form of a range, which is what
  # every range built by hex_solver is kept in:
  # * A bound between a version u and the version s immediately after it
  #   (see predecessor/1) names s when the pre-release of u ends in a string,
  #   "> 1.0.0-rc" is ">= 1.0.0-rc.0" and "<= 1.0.0-rc" is "< 1.0.0-rc.0",
  #   and names u otherwise, ">= 1.0.1-0" is "> 1.0.0" and
  #   "< 1.0.0-rc.1.0" is "<= 1.0.0-rc.1"
  # * ">= 0.0.0-0" is no lower bound and "< 0.0.0-0" is %Empty{}
  # * A range that allows no version is %Empty{}, a range that allows a
  #   single version is that %Version{}
  # * A missing bound has its include_min or include_max set to false
  defstruct min: nil,
            max: nil,
            include_min: false,
            include_max: false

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

  def normalize(%Range{} = range) do
    {min, include_min} = normalize_min(range.min, range.include_min)

    case normalize_max(range.max, range.include_max) do
      :empty -> %Empty{}
      {max, include_max} -> collapse(min, max, include_min, include_max)
    end
  end

  def normalize(%Elixir.Version{} = version), do: version

  @doc """
  Returns the version that comes immediately before `version`, or `nil`
  if there are infinitely many versions right below `version`.

  The pre-release `[0]` is the smallest pre-release of a version, and a
  pre-release `pre ++ [0]` is the smallest pre-release that comes after `pre`.
  """
  def predecessor(%Elixir.Version{pre: [0], patch: patch} = version) when patch > 0 do
    %{version | patch: patch - 1, pre: []}
  end

  def predecessor(%Elixir.Version{pre: [_, _ | _] = pre} = version) do
    case Enum.split(pre, -1) do
      {pre, [0]} -> %{version | pre: pre}
      {_pre, _last} -> nil
    end
  end

  def predecessor(%Elixir.Version{}), do: nil

  defp normalize_min(nil, _include_min), do: {nil, false}

  defp normalize_min(min, false) do
    if string_pre?(min), do: {successor(min), true}, else: {min, false}
  end

  defp normalize_min(min, true) do
    cond do
      minimum_version?(min) -> {nil, false}
      predecessor = named_predecessor(min) -> {predecessor, false}
      true -> {min, true}
    end
  end

  defp normalize_max(nil, _include_max), do: {nil, false}

  defp normalize_max(max, true) do
    if string_pre?(max), do: {successor(max), false}, else: {max, true}
  end

  defp normalize_max(max, false) do
    cond do
      minimum_version?(max) -> :empty
      predecessor = named_predecessor(max) -> {predecessor, true}
      true -> {max, false}
    end
  end

  # The predecessor of the version when a bound between them names the predecessor
  defp named_predecessor(version) do
    predecessor = predecessor(version)
    if predecessor && not string_pre?(predecessor), do: predecessor
  end

  defp string_pre?(%Elixir.Version{pre: pre}), do: is_binary(List.last(pre))

  # Only called for versions with a pre-release
  defp successor(%Elixir.Version{pre: pre} = version), do: %{version | pre: pre ++ [0]}

  defp collapse(nil, max, false, true) do
    if minimum_version?(max) do
      max
    else
      %Range{max: max, include_max: true}
    end
  end

  defp collapse(min, max, include_min, include_max) when min == nil or max == nil do
    %Range{min: min, max: max, include_min: include_min, include_max: include_max}
  end

  defp collapse(min, max, include_min, include_max) do
    case Version.compare(min, max) do
      :gt ->
        %Empty{}

      :eq ->
        if include_min and include_max, do: max, else: %Empty{}

      :lt ->
        cond do
          predecessor(max) != min ->
            %Range{min: min, max: max, include_min: include_min, include_max: include_max}

          not include_min and include_max ->
            max

          include_min and not include_max ->
            min

          true ->
            %Range{min: min, max: max, include_min: include_min, include_max: include_max}
        end
    end
  end

  defp minimum_version?(version) do
    match?(%Elixir.Version{major: 0, minor: 0, patch: 0, pre: [0]}, version)
  end

  def version_compare(nil, _right), do: :lt
  def version_compare(_left, nil), do: :lt
  def version_compare(left, right), do: Version.compare(left, right)

  defimpl String.Chars do
    defdelegate to_string(range), to: HexSolver.Constraint
  end

  defimpl Inspect do
    def inspect(range, _opts) do
      "#Range<#{HexSolver.Constraint.to_string(range)}>"
    end
  end
end
