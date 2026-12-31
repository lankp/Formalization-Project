/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/DifferentialsAndValuative/EtaleFlatUnramified.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Preliminaries.CommutativeAlgebra.Unramified.Properties
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.MorphismsOfSchemes.Unramified.Defs

/-!
# Étale morphisms are the flat G-unramified morphisms

## Main results

* `AlgebraicGeometry.etaleAt_iff_isFlatAt_and_gUnramifiedAt`: a morphism is étale at a point if and
  only if it is flat and G-unramified there.
* `AlgebraicGeometry.etale_iff_flat_and_gUnramified`: a morphism is étale if and only if it is flat
  and G-unramified.

## References

* [Stacks Project, Tag 02GV](https://stacks.math.columbia.edu/tag/02GV)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A morphism that is étale at a point is flat and G-unramified there. -/
theorem isFlatAt_and_gUnramifiedAt_of_etaleAt {X S : Scheme.{u}} {f : X ⟶ S} {x : X}
    (hEt : EtaleAt f x) :
    IsFlatAt (LocallyRingedSpace.forgetToSheafedSpace.map f.toLRSHom) x ∧ GUnramifiedAt f x := by
  obtain ⟨U, hU, hxU, V, hV, hUV, hEtUV⟩ := hEt
  let g := f.resLE V U hUV
  have hEtg : Etale g := by
    have : IsAffine U.toScheme := hU
    have : IsAffine V.toScheme := hV
    exact (HasRingHomProperty.iff_of_isAffine (P := @Etale)).2
      ((RingHom.Etale.respectsIso.arrow_mk_iso_iff (arrowResLEAppIso f V U hUV)).2 hEtUV)
  have hflat : (f.stalkMap x).hom.Flat :=
    (RingHom.Flat.respectsIso.arrow_mk_iso_iff (Scheme.Hom.resLEStalkMap f hUV ⟨x, hxU⟩)).mp
      ((Flat.iff_flat_stalkMap g).mp inferInstance ⟨x, hxU⟩)
  let : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  have : Algebra.Etale Γ(S, V) Γ(X, U) := RingHom.etale_algebraMap.mp hEtUV
  exact ⟨hflat, ⟨U, hU, hxU, V, hV, hUV, Algebra.GUnramified.of_etale⟩⟩

/-- Let `B` be a G-unramified algebra over `A` and `q` a prime of `B` over `p`. If `B_q` is flat
over `A_p`, then `B[1/r]` is étale over `A` for some `r ∉ q`. -/
private theorem exists_etale_away_of_flat_localRingHom {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.GUnramified A B] (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime]
    (hpq : p = q.comap (algebraMap A B))
    (h : (Localization.localRingHom p q (algebraMap A B) hpq).Flat) :
    ∃ r ∉ q, Algebra.Etale A (Localization.Away r) := by
  have : q.LiesOver p := ⟨hpq⟩
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver p q
  have : IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime q) := inferInstance
  have : Module.Flat (Localization.AtPrime p) (Localization.AtPrime q) :=
    RingHom.flat_algebraMap_iff.mp h
  have : Algebra.IsUnramifiedAt A q :=
    (Algebra.formallyUnramified_iff_forall (R := A) (A := B)).mp
      Algebra.GUnramified.formallyUnramified ⟨q, inferInstance⟩
  have : Module.Finite p.ResidueField q.ResidueField := inferInstance
  have : Algebra.IsSeparable p.ResidueField q.ResidueField := inferInstance
  have : Algebra.IsEtaleAt A q := Algebra.IsEtaleAt.of_flat_of_map_eq_maximalIdeal p q
    ((Algebra.isUnramifiedAt_iff_map_eq A p q).mp ‹_›).2
  exact Algebra.exists_etale_of_isEtaleAt (R := A) q

/-- A morphism that is flat and G-unramified at a point is étale there. -/
theorem etaleAt_of_isFlatAt_of_gUnramifiedAt {X S : Scheme.{u}} {f : X ⟶ S} {x : X}
    (hflat : IsFlatAt (LocallyRingedSpace.forgetToSheafedSpace.map f.toLRSHom) x)
    (hGU : GUnramifiedAt f x) : EtaleAt f x := by
  obtain ⟨U, hU, hxU, V, hV, hUV, hG⟩ := hGU
  let A := Γ(S, V)
  let B := Γ(X, U)
  let : Algebra A B := (f.appLE V U hUV).hom.toAlgebra
  have hcomap := congrArg PrimeSpectrum.asIdeal
    (IsAffineOpen.comap_primeIdealOf_appLE V hV U hU hUV hxU)
  obtain ⟨r, hr, hEtaleAway⟩ := exists_etale_away_of_flat_localRingHom _ _ hcomap.symm
    ((RingHom.Flat.respectsIso.arrow_mk_iso_iff
      (IsAffineOpen.arrowStalkMapIso f V hV U hU hUV hxU)).mp hflat)
  let W : X.Opens := X.basicOpen r
  have hWU : W ≤ U := Scheme.basicOpen_le X r
  have hWV : W ≤ f ⁻¹ᵁ V := hWU.trans hUV
  have hxW : x ∈ W := by
    have hpre : hU.primeIdealOf ⟨x, hxU⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen r := by
      rwa [hU.fromSpec_preimage_basicOpen]
    simpa [W, hU.fromSpec_primeIdealOf] using
      (show hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩) ∈ X.basicOpen r from hpre)
  let : Algebra B Γ(X, W) := (X.presheaf.map (homOfLE hWU).op).hom.toAlgebra
  have : IsLocalization.Away r Γ(X, W) := hU.isLocalization_basicOpen r
  let : Algebra A Γ(X, W) := (f.appLE V W hWV).hom.toAlgebra
  have : IsScalarTower A B Γ(X, W) := IsScalarTower.of_algebraMap_eq fun a ↦
    (congrArg (fun φ : Γ(S, V) ⟶ Γ(X, W) ↦ φ.hom a)
      (Scheme.Hom.appLE_map (f := f) (U := V) (V := U) hUV (homOfLE hWU).op)).symm
  have : Algebra.Etale A (Localization.Away r) := hEtaleAway
  have : Algebra.Etale A Γ(X, W) :=
    Algebra.Etale.of_equiv
      ((IsLocalization.algEquiv (Submonoid.powers r) (Localization.Away r)
        Γ(X, W)).restrictScalars A)
  exact ⟨W, hU.basicOpen r, hxW, V, hV, hWV,
    RingHom.etale_algebraMap.mpr ‹Algebra.Etale A Γ(X, W)›⟩

/-- A morphism of schemes is étale at a point if and only if it is flat and G-unramified there
([Stacks, Tag 02GV]). -/
@[stacks 02GV "at a point", ega "IV 17.6.2" "more general", sga "3 XI 1.4" "more general"]
theorem etaleAt_iff_isFlatAt_and_gUnramifiedAt {X S : Scheme.{u}}
    (f : X ⟶ S) (x : X) :
    EtaleAt f x ↔
      (IsFlatAt (LocallyRingedSpace.forgetToSheafedSpace.map f.toLRSHom) x ∧
        GUnramifiedAt f x) :=
  ⟨isFlatAt_and_gUnramifiedAt_of_etaleAt, fun h ↦ etaleAt_of_isFlatAt_of_gUnramifiedAt h.1 h.2⟩

/-- A morphism of schemes is étale if and only if it is flat and G-unramified ([Stacks, Tag 02GV]).
-/
@[stacks 02GV "globally", ega "IV 17.6.2", sga "3 XI 1.4" "more general"]
theorem etale_iff_flat_and_gUnramified {X S : Scheme.{u}} (f : X ⟶ S) :
    Etale f ↔ (Flat f ∧ GUnramified f) := by
  constructor
  · intro hEt
    exact ⟨inferInstance, ⟨fun x ↦ ((etaleAt_iff_isFlatAt_and_gUnramifiedAt f x).mp
      ((etale_iff_forall_etaleAt f).mp hEt x)).2⟩⟩
  · rintro ⟨hflat, hGU⟩
    exact (etale_iff_forall_etaleAt f).mpr (fun x ↦
      (etaleAt_iff_isFlatAt_and_gUnramifiedAt f x).mpr
        ⟨(Flat.iff_flat_stalkMap f).mp hflat x, hGU.gUnramifiedAt x⟩)

end AlgebraicGeometry
