This is the second case study of the CPP submission *Verified Compilation Modulo Custom Type and Function Implementations in Rocq*.

It is a fork of the verified MetaRocq → Malfunction verified extraction work.

# Installation

To use this development, we suggest creating a new OPAM switch and installing the dependencies.

    opam switch create coq-malfunction --packages="ocaml-variants.4.14.1+options,ocaml-option-flambda"
    eval $(opam env --switch=coq-malfunction)
    opam repo add coq-released https://coq.inria.fr/opam/released
    opam pin -n -y "https://github.com/MetaRocq/metarocq.git#v1.3.2-8.19"
    opam pin -n -y "https://github.com/stedolan/malfunction.git#master"
    opam install . --deps-only

The Rocq development is built with

    make

The full artifact, including the extraction plugin, is built with

    make all
    make install

# Structure of the Artifact

The Rocq development is in `theories/`.

The compiler is implement in [Compile.v](theories/Compile.v), proven correct in [CompileCorrect.v](theories/CompileCorrect.v).

The backends are the default backend ([CompileDefault.v](theories/CompileDefault.v) and [DefaultCorrect.v](theories/DefaultCorrect.v)).

The full pipeline is instantiated in [Pipeline.v](theories/Pipeline.v) and [PipelineCorrect.v](theories/PipelineCorrect.v).

Files [Hashcons.v](theories/Hashcons.v), [HashconsRec.v](theories/HashconsRec.v), and [HashConsBool.v](theories/HashconsRec.v) are three different variants of the hash-consing backend, with demos in [HashconsDemo.v](theories/HashconsDemo.v).

Everything else is from the upstream development.

## Main definitions and theorems

### The compiler

The compiler is defined in [Compile.v](theories/Compile.v).

- Custom implementations: [constr_impl, elim_impl, proj_impl](theories/Compile.v#83)
- Compilation of terms: [compile](theories/Compile.v#161)

### Compiler correctness

Correctness is proven in [CompileCorrect.v](theories/CompileCorrect.v).

- Value relation: [Inductive val_rel](theories/CompileCorrect.v#1272) 
- Proof obligations for the custom implementations: [uci_correct](theories/CompileCorrect.v#1505)
- Main theorem: [forward_sim](theories/CompileCorrect.v#1708), and [forward_sim_wf](theories/CompileCorrect.v#2056)

### The pipeline

- First-order theorem: [verified_malfunction_pipeline_theorem](theories/PipelineCorrect.v#625)
- General theorem using the value relation: [malfunction_pipeline_theorem_any_type](theories/PipelineCorrect.v#819)

### Backends

We have two backends, the default one and one for hash-consing a very simple type.

The default representation lives in [CompileDefault.v](theories/CompileDefault.v), and is proven correct in [DefaultCorrect.v](theories/DefaultCorrect.v) with [uci_correct_default](theories/DefaultCorrect.v#473).

We have three hash-consing backend, for three different types.

- The first one is the one described in the paper, a type with 8 nullary constructors. It is located in [Hashcons.v](theories/Hashcons.v): [hc_uci](theories/Hashcons.v#323), [hc_uci_correct](theories/Hashcons.v#753).
- `t = Done | Pair of (t * t)`, in [HashconsRec.v](theories/HashconsRec.v). [hr_uci_correct](theories/HashconsRec.v#2247).
- `u = B of bool | Pair of (u * u)`, in [HashconsBool.v](theories/HashconsBool.v). Proven correct assuming the implementation of `bool` is injective. [hb_uci_correct](theories/HashconsBool.v#1319).

### Demo

[HashconsDemo.v](theories/HashconsDemo.v) contains a demo of the first hash-consing backend: [c_correct](theories/HashconsDemo.v#174) proves that a simple example is correctly compiled. 
