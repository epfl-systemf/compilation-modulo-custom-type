This is the first case study of the CPP submission *Verified Compilation Modulo Custom Type and Function Implementations in Rocq*.

To use this development, we suggest creating a new OPAM switch and installing the dependencies.

    opam switch create verif-modulo-custom-type-cpp ocaml-base.compiler.4.14.0
    opam switch verif-modulo-custom-type-cpp
    eval $(opam env)
    opam install rocq-core rocq-stdlib coq-compcert dune

Then `dune` can be used to build everything:

    dune build

One can run the generated C programs with `dune`:
    
    dune build @crun/runsort --force
    dune build @crun/runpool --force
    
    
The Rocq development is located in `theories/` and is structured as follows:
- `Source/` contains the source language and its semnatics
- `Compiler/` contains the compiler to Clight, and the backends
- `Demo/` contains the demo: sorting a list and allocating a simple list
- Other directories contain libraries and tools.
