/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedEffaceability/EffaceabilityInput.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Abelian.DeltaFunctor.Transport
public import Preliminaries.CohomologyOfSheaves.CechDerived.CechIsTheDerivedFunctor
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable

/-!
# The effaceability input of Stacks 01EN

Stacks 01EN compares the Čech cohomology δ-functor of a covering with the right-derived
δ-functor of its degree-zero part. Its proof has two inputs; this file is about the first,
the *effaceability* of the Čech δ-functor. `DCAG.Cohomology.CechDerived` carries that input
as the hypothesis

`∀ (n : ℕ) (I : Modules R), Injective I → IsZero ((cechCohomologyFunctor R 𝒰 (n + 1)).obj I)`,

the vanishing of the higher Čech cohomology of an injective presheaf of modules. This file
replaces that hypothesis by the strictly weaker `DeltaFunctor.Effaceable` — only *some*
monomorphism out of each object need be killed in each positive degree, and no injective
objects are needed — and records the reformulation of the vanishing as exactness of the Čech
complex, which is the shape in which the remaining mathematics is naturally proved.

## Main definitions

* `CategoryTheory.DeltaFunctor.appIso`: the degree-`n` component of an isomorphism of
  δ-functors, as an isomorphism of functors.

## What is still missing

The effaceability itself is **not** proved here, and it does not follow from the project's
formalizations of Stacks 01EL and 01EM. Those two live in a different category: 01EL
(`DCAG.Ch20.Sec10.Tag01EL`) and 01EM (`DCAG.Ch20.Sec10.Tag01EM`) are stated for
the bespoke structure `StacksCechPresheaf.ModPresheaf X` of a ringed space `X`, which carries a
`Category` and a `Preadditive` instance and nothing more — no zero object, no kernels, no
abelian structure, hence no notion of injective object and no homology of its complexes — and
there is no comparison functor between it and the `CategoryTheory.PresheafOfModules` of 01EN.
The missing mathematics is therefore the Hom-complex presentation of the Čech complex *inside*
`PresheafOfModules`: the chain complex `K(𝒰)` of direct sums of extensions by zero, which is a
complex of projectives there because `PresheafOfModules.freeYoneda` is left adjoint to an exact
evaluation, together with the identification `Hom(K(𝒰), -) ≅ Č(𝒰, -)` of 01EL and the
positive-degree acyclicity of `K(𝒰)` of 01EM. For an injective `F` the functor `Hom(-, F)` is
exact, and the vanishing follows.

## References

* [Stacks Project, Tag 01EN](https://stacks.math.columbia.edu/tag/01EN)
* [Stacks Project, Tag 010T](https://stacks.math.columbia.edu/tag/010T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite TopologicalSpace
open DCAG.Cohomology.CechDerived

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.DeltaFunctor

section Componentwise

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] {B : Type u₂} [Category.{v₂} B]
  [Preadditive B]

/-- The degree-`n` component of an isomorphism of δ-functors is an isomorphism of functors:
composition and the identity of the category of δ-functors of Stacks 010R are componentwise. -/
def appIso {F G : DeltaFunctor A B} (α : F ≅ G) (n : ℕ) : F.functor n ≅ G.functor n where
  hom := α.hom.app n
  inv := α.inv.app n
  hom_inv_id := congrArg (fun h : F ⟶ F ↦ h.app n) α.hom_inv_id
  inv_hom_id := congrArg (fun h : G ⟶ G ↦ h.app n) α.inv_hom_id

/-- The forward map of `appIso` is the degree-`n` component of the isomorphism. -/
@[simp]
lemma appIso_hom {F G : DeltaFunctor A B} (α : F ≅ G) (n : ℕ) :
    (appIso α n).hom = α.hom.app n :=
  rfl

/-- The inverse map of `appIso` is the degree-`n` component of the inverse isomorphism. -/
@[simp]
lemma appIso_inv {F G : DeltaFunctor A B} (α : F ≅ G) (n : ℕ) :
    (appIso α n).inv = α.inv.app n :=
  rfl

end Componentwise

end CategoryTheory.DeltaFunctor

end
