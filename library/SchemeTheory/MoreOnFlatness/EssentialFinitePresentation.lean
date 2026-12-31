/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/EssentialFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.CommutativeAlgebra.Flat.FibreCriterionNilpotent
public import Preliminaries.CommutativeAlgebra.Flat.FibrewiseCriterionEssFPBase
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Localization.Ideal

/-!
# Ring maps essentially of finite presentation

The stalk maps of a morphism of schemes locally of finite presentation are essentially of finite
presentation.

## Main results

* `RingHom.essentiallyOfFinitePresentation_respectsIso`: invariance under isomorphisms
* `RingHom.EssentiallyOfFinitePresentation.localRingHom_of_finitePresentation`: the local ring map
  $R_{f^{-1}(q)} → S_q$ of a ring map $f : R → S$ of finite presentation is essentially of finite
  presentation
* `AlgebraicGeometry.LocallyOfFinitePresentation.essentiallyOfFinitePresentation_stalkMap`

## References

* [Stacks Project, Tag 00QM](https://stacks.math.columbia.edu/tag/00QM)
-/

@[expose] public section

open CategoryTheory

universe u

namespace RingHom

/-- The composite of a ring isomorphism with a ring map essentially of finite presentation is
essentially of finite presentation. -/
theorem EssentiallyOfFinitePresentation.comp_ringEquiv_source {R R₂ S : Type u} [CommRing R]
    [CommRing R₂] [CommRing S] {f : R →+* S} (hf : f.EssentiallyOfFinitePresentation)
    (e : R₂ ≃+* R) : (f.comp (e : R₂ →+* R)).EssentiallyOfFinitePresentation := by
  let := f.toAlgebra
  obtain ⟨A, _, _, _, _, _, T, hloc⟩ := hf
  let := (f.comp (e : R₂ →+* R)).toAlgebra
  let : Algebra R₂ A := ((algebraMap R A).comp (e : R₂ →+* R)).toAlgebra
  have : IsScalarTower R₂ A S := IsScalarTower.of_algebraMap_eq' <| by
    change f.comp (e : R₂ →+* R) = (algebraMap A S).comp ((algebraMap R A).comp (e : R₂ →+* R))
    exact congrArg (·.comp (e : R₂ →+* R)) (IsScalarTower.algebraMap_eq R A S)
  have : Algebra.FinitePresentation R₂ A :=
    RingHom.finitePresentation_algebraMap.mp
      (RingHom.finitePresentation_respectsIso.2 (algebraMap R A) e
        (RingHom.finitePresentation_algebraMap.mpr inferInstance))
  exact RingHom.EssentiallyOfFinitePresentation.of_isLocalization (C := A) T

/-- Being essentially of finite presentation is invariant under isomorphisms of the source and of
the target. -/
theorem essentiallyOfFinitePresentation_respectsIso :
    RingHom.RespectsIso
      (fun {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) =>
        f.EssentiallyOfFinitePresentation) :=
  ⟨fun _ e hf => hf.comp_ringEquiv e, fun _ e hf => hf.comp_ringEquiv_source e⟩

/-- Let `f : R →+* S` be of finite presentation and let `q` be a prime ideal of `S`. The local ring
map `R_{f⁻¹ q} → S_q` is essentially of finite presentation. -/
theorem EssentiallyOfFinitePresentation.localRingHom_of_finitePresentation {R S : Type u}
    [CommRing R] [CommRing S] (f : R →+* S) (hf : f.FinitePresentation) (q : Ideal S)
    [q.IsPrime] :
    (Localization.localRingHom (q.comap f) q f rfl).EssentiallyOfFinitePresentation := by
  set p := q.comap f with hp
  have hple : p.primeCompl ≤ Submonoid.comap f q.primeCompl := fun _ hx => hx
  have hle : p.primeCompl.map f ≤ q.primeCompl := by
    simpa [Submonoid.map_le_iff_le_comap] using hple
  let C := Localization (p.primeCompl.map f)
  let : Algebra C (Localization.AtPrime q) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ (p.primeCompl.map f) q.primeCompl hle
  have : IsScalarTower S C (Localization.AtPrime q) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ _ hle
  have : IsLocalization (q.primeCompl.map (algebraMap S C)) (Localization.AtPrime q) :=
    IsLocalization.isLocalization_of_submonoid_le _ _ (p.primeCompl.map f) q.primeCompl hle
  let g : Localization.AtPrime p →+* C :=
    IsLocalization.map (M := p.primeCompl) (T := p.primeCompl.map f) C f p.primeCompl.le_comap_map
  have hg : g.FinitePresentation :=
    RingHom.finitePresentation_localizationPreserves f p.primeCompl _ _ hf
  have heq : Localization.localRingHom p q f rfl =
      (algebraMap C (Localization.AtPrime q)).comp g := by
    apply IsLocalization.ringHom_ext p.primeCompl
    ext x
    simp [Localization.localRingHom, g, ← IsScalarTower.algebraMap_apply]
  rw [heq]
  let : Algebra (Localization.AtPrime p) C := g.toAlgebra
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    ((algebraMap C (Localization.AtPrime q)).comp g).toAlgebra
  have : IsScalarTower (Localization.AtPrime p) C (Localization.AtPrime q) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FinitePresentation (Localization.AtPrime p) C := hg
  exact RingHom.EssentiallyOfFinitePresentation.of_isLocalization (C := C)
    (q.primeCompl.map (algebraMap S C))

end RingHom

namespace AlgebraicGeometry

/-- The stalk maps of a morphism of schemes locally of finite presentation are essentially of finite
presentation. -/
theorem LocallyOfFinitePresentation.essentiallyOfFinitePresentation_stalkMap {X Y : Scheme.{u}}
    (f : X ⟶ Y) [LocallyOfFinitePresentation f] (x : X) :
    (f.stalkMap x).hom.EssentiallyOfFinitePresentation :=
  HasRingHomProperty.stalkMap_of_respectsIso (P := @LocallyOfFinitePresentation)
    RingHom.essentiallyOfFinitePresentation_respectsIso
    (fun f hf J _ =>
      RingHom.EssentiallyOfFinitePresentation.localRingHom_of_finitePresentation f hf J)
    inferInstance x

end AlgebraicGeometry

end
