/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/RingEquivTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.ExtendScalars.AlongARingIsomorphism
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.HomComplex.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.BifunctorFlip
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Preliminaries.MoreOnAlgebra.Homology.SpectralSequence.Tor
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.ProjectiveResolution
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorLargeUniverse
public import Preliminaries.Tags.StacksAttribute

/-!
# Transport along a ring isomorphism of the target

Let `ε : S ≃+* T` be an isomorphism of commutative rings. Restriction of scalars along `ε⁻¹`
relabels an `S`-module as a `T`-module, `DCAG.ScalarTransport.relabel`; it is an
equivalence of categories, and two things are transported along it here.

* *Termwise extension of scalars*: for a ring map `φ : B → S`, extension of scalars along the
  composite `ε ∘ φ : B → T` is extension of scalars along `φ` followed by the relabelling.  This
  is `DCAG.ScalarTransport.extendScalarsCompRelabelIso`, and
  `DCAG.ScalarTransport.extendScalarsCompRelabelComplexIso` is the same statement for the
  induced functors on cochain complexes.
* *The Hom complex*: relabelling the `S`-linear Hom complex of two complexes of `S`-modules gives
  the `T`-linear Hom complex of their relabellings,
  `DCAG.ScalarTransport.homComplexRelabelIso`.

The two combine into `DCAG.ScalarTransport.nonempty_extendScalars_iso_homComplexR_comp`:
a complex whose termwise extension of scalars along `φ` is the Hom complex of the termwise
extensions of two further complexes has the same property along `ε ∘ φ`.
-/

@[expose] public section

open CategoryTheory CochainComplex CochainComplex.HomComplex
open DCAG.HomComplex.TensorHomMap

universe u

namespace DCAG.ScalarTransport

noncomputable section

/-! ### The Hom complex is functorial in both arguments -/

section Congr

variable (R : Type*) [Ring R] {C : Type*} [Category C] [Preadditive C] [Linear R C]

/-- Precomposition and postcomposition on the Hom complex commute: both send a cochain `z` to
`g ∘ z ∘ h`. -/
@[reassoc]
theorem postcomp_precomp {L' L M M' : CochainComplex C ℤ} (g : L' ⟶ L) (h : M ⟶ M') :
    postcomp R L M M' h ≫ precomp R L' L M' g =
      precomp R L' L M g ≫ postcomp R L' M M' h := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext <| LinearMap.ext fun z => ?_
  change (Cochain.ofHom g).comp (z.comp (Cochain.ofHom h) (add_zero n)) (zero_add n) =
    ((Cochain.ofHom g).comp z (zero_add n)).comp (Cochain.ofHom h) (add_zero n)
  exact (Cochain.comp_assoc (Cochain.ofHom g) z (Cochain.ofHom h) (zero_add n) (add_zero n)
    (by omega)).symm

end Congr

end

end DCAG.ScalarTransport

end
