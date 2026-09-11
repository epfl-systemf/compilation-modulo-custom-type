This is the first case study of the CPP submission *Verified Compilation Modulo Custom Type and Function Implementations in Rocq*.

To use this development, we suggest creating a new OPAM switch and installing the dependencies.

    opam switch create verif-modulo-custom-type-cpp ocaml-base.compiler.4.14.0
    opam install rocq-core rocq-stdlib coq-compcert dune

Then `dune` can be used to build everything:

    dune build
