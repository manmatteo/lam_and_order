# A nix flake with nix-unstable and ocamlPackages.elpi

{
  description = "Working env with rocq-mcp and elpi";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    my-nixpkgs.url = "path:/Users/matteo/repo/mmanighe/my-nixpkgs";
    my-nixpkgs.inputs.nixpkgs.follows = "nixpkgs";
    opam-nix.url = "github:tweag/opam-nix";
    opam-repository.url = "github:ocaml/opam-repository";
    opam-repository.flake = false;
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs = { self, nixpkgs, my-nixpkgs, flake-utils, opam-nix, opam-repository }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = nixpkgs.legacyPackages.${system};
        pytanque = my-nixpkgs.packages.${system}.pytanque;
        rocq-mcp = my-nixpkgs.packages.${system}.rocq-mcp;
        # rocq-scope = my-nixpkgs.lib.mkRocqScope {
        #   inherit nixpkgs opam-nix opam-repository system;
        #   query = {
        #     coq-lsp = "0.2.3+9.0";
        #     elpi = "*";
        #     rocq-stdlib = "*";
        #   };
        # };
        leo3 = pkgs.leo3-bin.overrideAttrs (oldAttrs: {
          meta = (oldAttrs.meta or {}) // {
          platforms = (oldAttrs.meta.platforms or []) ++ [ system ];
          };
        });
      in
      {
      # legacyPackages = rocq-scope;
      packages.default = nixpkgs.legacyPackages.${system}.bash;
      packages.rocq-mcp = rocq-mcp;
      packages.pytanque = pytanque;
      devShells.default = pkgs.mkShell {
        buildInputs = [
          pkgs.git
        ]
        # ++ (with self.legacyPackages.${system}; [
        #   coq-lsp
        #   elpi
        #   rocq-stdlib
        # ])
        ++ [
          rocq-mcp
          pytanque
          pkgs.rocqPackages.stdlib
          pkgs.rocqPackages.rocq-core
          pkgs.coqPackages.coq-lsp
          pkgs.ocamlPackages.elpi
          pkgs.lean4
          pkgs.z3
          pkgs.vampire
          pkgs.texliveFull
	        leo3
        ];
        shellHook = ''
          if command -v rocq >/dev/null 2>&1; then
            rocq_root="$(dirname "$(dirname "$(command -v rocq)")")"
            export ROCQLIB="$rocq_root/lib/coq"
            export ROCQRUNTIMELIB="$rocq_root/lib/rocq-runtime"
          fi
        '';
      };
  });
}
