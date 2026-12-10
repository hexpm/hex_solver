defmodule HexSolverLaws.MixProject do
  use Mix.Project

  def project do
    [
      app: :hex_solver_laws,
      version: "0.1.0",
      elixir: "~> 1.18",
      elixirc_paths: elixirc_paths(Mix.env()),
      deps: deps()
    ]
  end

  defp elixirc_paths(:test), do: ["test/support"]
  defp elixirc_paths(_), do: []

  defp deps do
    [
      {:hex_solver, path: ".."},
      {:lynx, github: "josevalim/lynx", ref: "0f0ab5a21d09a593952579c10089035fc93c40f7"}
    ]
  end
end
