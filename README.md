This is the first case study of the CPP submission *Verified Compilation Modulo Custom Type and Function Implementations in Rocq*.

# Installation 

To use this development, we suggest creating a new OPAM switch and installing the dependencies.

    opam switch create verif-modulo-custom-type-cpp ocaml-base-compiler.4.14.4
    opam switch verif-modulo-custom-type-cpp
    eval $(opam env)
    opam install rocq-core rocq-stdlib coq-compcert dune

Then `dune` can be used to build everything:

    dune build

One can run the generated C programs with `dune`:
    
    dune build @crun/runsort --force
    dune build @crun/runpool --force
    

# Structure of the Artifact

The Rocq development is located in `theories/` and is structured as follows:
- `Source/` contains the source language and its semantics
- `Compiler/` contains the compiler to Clight, and the backends
- `Demo/` contains the demo: sorting a list and allocating a simple list
- Other directories contain libraries and tools.

## Main definitions and theorems

### Source

The source is defined in file [Calculus.v](theories/Source/Calculus.v).

- Source syntax: [Inductive exp](theories/Source/Calculus.v#9)
- Source semantics: [Inductive eval](theories/Source/Calculus.v#118)

### Compiler
The compiler is defined in file [LowerClight.v](theories/Compiler/LowerClight.v).

- Custom implementations: [LowerClight.v, lines 302 to 318](theories/Compiler/LowerClight.v#302)
- Compilation of expressions: [lower_exp](theories/Compiler/LowerClight.v#381)

### Compiler Correctness

Compiler correctness is proven in file [LowerClightCorrect.v](theories/Compiler/LowerClightCorrect.v).
- Compiler correctness: [Section Correctness](theories/Compiler/LowerClightCorrect.v#117)
- Proof obligations for the custom implementations: [uci_correct](theories/Compiler/LowerClightCorrect.v#537), [uti_correct](theories/Compiler/LowerClightCorrect.v#569), and [forward_sim_funcall_custom](theories/Compiler/LowerClightCorrect.v#1000)
- Value relation: [Inductive val_rel](theories/Compiler/LowerClightCorrect.v#364)
- Main theorem: [forward_sim](theories/Compiler/LowerClightCorrect.v#1673)

### Backends

Our backends are implemented and verified in files [LowerClightDefault.v](theories/Compiler/LowerClightDefault.v), [LowerClightChar.v](theories/Compiler/LowerClightChar.v)], [LowerClightArray.v](theories/Compiler/LowerClightArray.v)], and [LowerClightAlloc.v](theories/Compiler/LowerClightAlloc.v)].

### Demo
Our compiler and backends are exercised in the `Demo/` directory.

The `sort` example is defined in file [SortProgram.v](theories/Demo/SortProgram.v), is proven correct in [SortProof.v](theories/Demo/SortProof.v).

[SortCompile.v](theories/Demo/SortCompile.v) compiles and instantiate the compiler correctness for each of the backends. The correctness theorems are named `main_correct`.

[Char_Le.v](theories/Demo/Char_Le.v) demonstrate how we can prove the correctness of a custom function, in this case the comparison function for characters.

The `pool` demo is an example of a custom allocator that allocates values inside a large pool by bumping an offset into this buffer. This demo is entirely contained in [PoolDemo.v](theories/Demo/PoolDemo.v), with the main theorem being [main_correct](theories/Demo/PoolDemo.v#442)

It is possible to run the demos with

    dune build @crun/runsort --force
    dune build @crun/runpool --force
    
What this does is extract the generated Clight to an OCaml datatype, then use CompCert's Clight printer to output C programs, and then compile these programs and link them with short wrappers that can be found in `crun/`.

The expected output is:

```
[default]     sorted: 1 2 3
[char]        sorted: 1 2 3
[char-array]  sorted: 1 2 3 
```
and
```
head tag      = 3 (Cons)
  car         = 0 (False)
  cdr tag     = 2 (Nil)
result offset = 4 words into pool_data
bump          = 7
pool moved    = no (still static chunk)
```
For this last demo, the first three lines report the tags read in the pool buffer, and then shows that the constructed value lies 4 offsets past the start of the pool, as expected. 7 is where the next constructed value will be. Since the size of the pool has not been exceeded, we have that the pool wasn't moved.
