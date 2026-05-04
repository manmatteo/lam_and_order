# A nix flake with nix-unstable and ocamlPackages.elpi

{
  description = "Working env with rocq-mcp and elpi";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    nixfiles.url = "path:/Users/matteo/repo/mmanighe/nixfiles";
    nixfiles.inputs.nixpkgs.follows = "nixpkgs";
    opam-nix.url = "github:tweag/opam-nix";
    opam-repository.url = "github:ocaml/opam-repository";
    opam-repository.flake = false;
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs = { self, nixpkgs, nixfiles, flake-utils, opam-nix, opam-repository }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = nixpkgs.legacyPackages.${system};
        pytanque = nixfiles.packages.${system}.pytanque;
        rocq-mcp = nixfiles.packages.${system}.rocq-mcp;
        rocq-scope = nixfiles.lib.mkRocqScope {
          inherit nixpkgs opam-nix opam-repository system;
          query = {
            coq-lsp = "*";
            elpi = "*";
          };
        };
        leo3 = pkgs.leo3-bin.overrideAttrs (oldAttrs: {
          meta = (oldAttrs.meta or {}) // {
          platforms = (oldAttrs.meta.platforms or []) ++ [ system ];
          };
        });
      in
      {
      legacyPackages = rocq-scope;
      packages.default = nixpkgs.legacyPackages.${system}.bash;
      packages.rocq-mcp = rocq-mcp;
      packages.pytanque = pytanque;
      devShells.default = nixfiles.lib.mkCommonDevShell {
        inherit pkgs;
        extraBuildInputs = (with self.legacyPackages.${system}; [
          coq-lsp
          elpi
        ]) ++ [
          rocq-mcp
          pytanque
          pkgs.lean4
          pkgs.z3
          pkgs.vampire
	        leo3
        ];
      };
  });
}
