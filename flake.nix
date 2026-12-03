{
  description = "Target-independent VeriFFI contracts and the WasmCert instance";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/fb9c9907f7655e040a5fedc979c80d386d7e7813";
  outputs = { self, nixpkgs }:
    let
      each = nixpkgs.lib.genAttrs [ "x86_64-linux" "aarch64-linux" "aarch64-darwin" ];
      env = system:
        let pkgs = import nixpkgs {
          inherit system;
          config.allowUnfreePredicate = p: nixpkgs.lib.getName p == "compcert";
        };
        in { inherit pkgs; c = pkgs.coqPackages; };
    in {
      packages = each (system: let
        inherit (env system) pkgs c;
        mk = name: files: deps: pkgs.stdenvNoCC.mkDerivation {
          pname = "veriffi-${name}";
          version = "0.1-dev";
          src = self;
          nativeBuildInputs = [ c.coq ];
          propagatedBuildInputs = deps;
          buildPhase = ''
            for f in ${files}; do
              rocq compile -Q library VeriFFI.library -Q wasm VeriFFI.wasm "$f.v"
            done
          '';
          installPhase = ''
            for f in ${files}; do
              dst="$out/lib/coq/${c.coq.coq-version}/user-contrib/VeriFFI"
              install -D "$f.vo" "$dst/$f.vo"
            done
          '';
        };
        core = mk "core" "library/reification library/target_contract" [];
        wasm = (mk "wasm" "wasm/Contracts" [ core c.wasmcert ]).overrideAttrs (_: {
          buildPhase = "rocq compile -Q wasm VeriFFI.wasm wasm/Contracts.v";
        });
      in { inherit core wasm; default = core; certirocq = c.CertiRocq; });
      devShells = each (system: let inherit (env system) pkgs c;
        in { default = pkgs.mkShell {
          packages = [ c.coq c.CertiRocq self.packages.${system}.wasm ];
        }; });
      checks = each (system: let inherit (env system) pkgs c;
        in { release = pkgs.runCommand "veriffi-certirocq-release-check" {
          nativeBuildInputs = [ c.coq c.CertiRocq self.packages.${system}.wasm ];
        } ''
          cat > Compat.v <<'EOF'
          From CertiRocq.Plugin Require Import CertiRocq.
          From VeriFFI.wasm Require Import Contracts.
          Check export_contract.
          EOF
          rocq compile Compat.v
          touch $out
        ''; });
    };
}
