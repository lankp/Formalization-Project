/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/ModulesOverOpenSliceHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Morphisms of modules over an open from maps on sections

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.overHomOfSections`: linear maps `Γ(G, V) → Γ(F, V)` for the
  opens `V ≤ W` that commute with restriction are a morphism `G|_W ⟶ F|_W`. It is the only one with
  these values, by `DCAG.AlgebraicGeometry.IdealPowerColimit.over_hom_ext`.
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {T : Scheme.{u}} {G F : T.Modules}

/-- The morphism `G|_W ⟶ F|_W` with given values `Γ(G, V) → Γ(F, V)` on the sections over the opens
`V ≤ W`, which are linear and commute with restriction. -/
noncomputable def overHomOfSections (W : T.Opens)
    (f : ∀ (V : T.Opens), V ≤ W → (Γ(G, V) →ₗ[Γ(T, V)] Γ(F, V)))
    (hf : ∀ (V V' : T.Opens) (hVW : V ≤ W) (hV'V : V' ≤ V) (g : Γ(G, V)),
      F.presheaf.map (homOfLE hV'V).op (f V hVW g)
        = f V' (hV'V.trans hVW) (G.presheaf.map (homOfLE hV'V).op g)) :
    G.over W ⟶ F.over W where
  val :=
    { app := fun Y ↦ ModuleCat.ofHom (X := (G.over W).val.obj Y) (Y := (F.over W).val.obj Y)
        (f Y.unop.left (leOfHom Y.unop.hom))
      naturality := fun {Y Z} i ↦ by
        ext g
        exact (hf Y.unop.left Z.unop.left (leOfHom Y.unop.hom) (leOfHom i.unop.left) g).symm }

end AlgebraicGeometry.Scheme.Modules
