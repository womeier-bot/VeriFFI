# Installing VeriFFI (Rocq 9.1)

## Prerequisites

This installation requires opam.

## 1. Set up the opam environment

An opam branch with  OCaml 4.14.2: is required; for example, create a fresh opam switch:

```sh
opam switch create veriffi 4.14.2
eval "$(opam env)"
```

Add the Rocq package repository to the switch and update the package index:

```sh
opam repo add rocq-released https://rocq-prover.org/opam/released --switch=veriffi
opam update
```

Install Rocq 9.1.1, CompCert 3.17, VST 2.16, and CertiRocq:

```sh
opam install \
    coq.9.1.1 \
    coq-compcert.3.17 \
    coq-vst.2.16 \
    rocq-certirocq.0.9.1+9.1
```

## 2. Obtain the sources

Clone the Rocq 9.1-compatible branch of VeriFFI:

```sh
git clone -b rocq91-compat https://github.com/CertiRocq/VeriFFI.git
cd VeriFFI
```

Initialise the Git submodules:

```sh
git submodule update --init
```

This checks out the required revisions of CertiGraph and CertiRocq. 

## 3. Build VeriFFI

From the root of the VeriFFI repository, run:

```sh
make
```

This also builds the required CertiGraph development. Use a sequential build
for now, as parallel builds can cause race conditions when generating glue code.
