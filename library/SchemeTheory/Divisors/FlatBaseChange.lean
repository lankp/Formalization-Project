/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularIdealSheaf/FlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

import SchemeTheory.PropertiesOfSchemes.Serre
import Preliminaries.MoreOnAlgebra.CompleteIntersection.RingMap.Criteria
import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.SpreadToStandardOpen
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.RegularIsQuasiRegular
import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
import Preliminaries.CommutativeAlgebra.Flat.ReducedFibres
import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.MoreOnAlgebra.RegularIdealSheaf.Algebra
public import SchemeTheory.Divisors.Regular
import Preliminaries.MoreOnAlgebra.Descent

/-!
# Flat pullback of Koszul-exact sequences

## Main definitions

* `HasFlatStalks`: the stalk maps of a morphism of ringed spaces are flat.
* `pullbackSections`: the pullback of a family of sections.

## Main results

* `isKoszulSequenceExactOn_pullbackSections`: along a morphism with flat stalk maps the Koszul
  complex of the pullback stays exact in the degrees where it was.
* `hasFlatStalks_of_flat`: flat morphisms of schemes have flat stalk maps.

## References

* [Stacks Project, Lemma 31.21.14 (Tag 067P)](https://stacks.math.columbia.edu/tag/067P)
* [Stacks Project, Definition 31.21.2 (Tag 063D)](https://stacks.math.columbia.edu/tag/063D)
* [Stacks Project, Lemma 15.31.5 (Tag 062H)](https://stacks.math.columbia.edu/tag/062H)
* [Stacks Project, Lemma 10.69.5 (Tag 065L)](https://stacks.math.columbia.edu/tag/065L)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.QuasiRegular
open DCAG.RingTheory.QuasiRegular
open DCAG.RingTheory.RegularIdealSheaf
open scoped ExteriorAlgebra TensorProduct
open DCAG.RingedSpace

universe u

namespace DCAG.AlgebraicGeometry.RegularIdealSheaf

/-! ### Flat base change for the ring-level conditions -/

section RingLevel

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {r : ℕ}

/-- If the Koszul homology of a sequence in `R` vanishes in a degree, so does that of its image in a
flat `R`-algebra `S` ([Stacks, Tag 062H]). -/
private theorem isZero_koszulHomology_algebraMap [Module.Flat R S] (f : Fin r → R) (i : ℕ)
    (h : IsZero ((Koszul.seqComplex f).homology i)) :
    IsZero ((Koszul.seqComplex (fun j ↦ algebraMap R S (f j))).homology i) := by
  have h0 : IsZero ((Koszul.seqComplexTensor f R).homology i) :=
    h.of_iso (Koszul.homologySelfIso f i)
  rw [ModuleCat.isZero_iff_subsingleton] at h0
  have h1 := KoszulC.homology_baseChange_subsingleton (S := S) f R i h0
  obtain ⟨e⟩ := Koszul.homologyTensor_equiv_of_linearEquiv
    (fun j ↦ algebraMap R S (f j)) (TensorProduct.AlgebraTensorModule.rid R S S) i
  have h2 : Subsingleton ((Koszul.seqComplexTensor (R := S)
      (fun j ↦ algebraMap R S (f j)) S).homology i) := e.symm.toEquiv.subsingleton
  have h3 : IsZero ((Koszul.seqComplexTensor (R := S)
      (fun j ↦ algebraMap R S (f j)) S).homology i) :=
    ModuleCat.isZero_iff_subsingleton.mpr h2
  exact h3.of_iso (Koszul.homologySelfIso (R := S) (fun j ↦ algebraMap R S (f j)) i).symm

/-- Flat base change for Koszul homology, stated for any sequence equal to the image sequence.
Phrasing it this way avoids rewriting under the `HasHomology` instance of the Koszul complex,
whose type depends on the sequence. -/
private theorem isZero_koszulHomology_of_eq_algebraMap [Module.Flat R S] (f : Fin r → R)
    (g : Fin r → S) (hg : (fun j ↦ algebraMap R S (f j)) = g) (i : ℕ)
    (h : IsZero ((Koszul.seqComplex f).homology i)) :
    IsZero ((Koszul.seqComplex g).homology i) := by
  subst hg
  exact isZero_koszulHomology_algebraMap f i h

end RingLevel

/-! ### Morphisms with flat stalk maps -/

section Pullback

variable {X' X : LocallyRingedSpace.{u}} (h : X' ⟶ X)

/-- A morphism *has flat stalks* if every stalk map `O_{X,h(x)} → O_{X',x}` is flat. -/
def HasFlatStalks : Prop :=
  ∀ x : X', (LocallyRingedSpace.Hom.stalkMap h x).hom.Flat

/-- The images under `h^♯` of sections of `O_X` over `U`, as sections of `O_{X'}` over `h⁻¹U`. -/
noncomputable def pullbackSections (U : Opens X) {r : ℕ}
    (f : Fin r → X.presheaf.obj (op U)) :
    Fin r → X'.presheaf.obj (op ((Opens.map h.base).obj U)) :=
  fun i ↦ h.c.app (op U) (f i)

/-- The germ of a pulled-back section is the image of the germ under the stalk map. -/
theorem germFamily_pullbackSections (U : Opens X) {r : ℕ}
    (f : Fin r → X.presheaf.obj (op U)) (x : X') (hx : h.base x ∈ U) (i : Fin r) :
    germFamily X'.toRingedSpace ((Opens.map h.base).obj U)
        (pullbackSections h U f) x hx i
      = LocallyRingedSpace.Hom.stalkMap h x
          (germFamily X.toRingedSpace U f (h.base x) hx i) :=
  (AlgebraicGeometry.PresheafedSpace.stalkMap_germ_apply h.toHom U x hx (f i)).symm

/-- The germs of the pulled-back sections are the images of the germs under the stalk map. -/
private theorem germFamily_pullbackSections_eq (U : Opens X) {r : ℕ}
    (f : Fin r → X.presheaf.obj (op U)) (x : X') (hx : h.base x ∈ U) :
    germFamily X'.toRingedSpace ((Opens.map h.base).obj U) (pullbackSections h U f) x hx
      = fun i ↦ (LocallyRingedSpace.Hom.stalkMap h x).hom
          (germFamily X.toRingedSpace U f (h.base x) hx i) :=
  funext fun i ↦ germFamily_pullbackSections h U f x hx i

/-- Exactness of the Koszul complex of a sequence of sections in a set of degrees is inherited by
the pulled-back sequence along a morphism with flat stalk maps ([Stacks, Tag 062H]). -/
theorem isKoszulSequenceExactOn_pullbackSections (hflat : HasFlatStalks h) (U : Opens X) {r : ℕ}
    (f : Fin r → X.presheaf.obj (op U)) (P : ℕ → Prop)
    (hf : IsKoszulSequenceExactOn X.toRingedSpace U f P) :
    IsKoszulSequenceExactOn X'.toRingedSpace ((Opens.map h.base).obj U)
      (pullbackSections h U f) P := by
  intro x hx j hj
  have hfl := hflat x
  algebraize [(LocallyRingedSpace.Hom.stalkMap h x).hom]
  exact isZero_koszulHomology_of_eq_algebraMap (S := X'.presheaf.stalk x) _ _
    (germFamily_pullbackSections_eq h U f x hx).symm j (hf (h.base x) hx j hj)

end Pullback

/-! ### Flatness for a morphism of schemes -/

section Schemes

/-- A flat morphism of schemes has flat stalk maps. -/
theorem hasFlatStalks_of_flat {X' X : Scheme.{u}} (g : X' ⟶ X) [AlgebraicGeometry.Flat g] :
    HasFlatStalks g.toLRSHom :=
  fun x ↦ AlgebraicGeometry.Flat.stalkMap g x

end Schemes

end DCAG.AlgebraicGeometry.RegularIdealSheaf

end
