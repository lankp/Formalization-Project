/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/ChartValuativeExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RefinedValuativeCriterion.SiteObjectSpecMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ValuativeCriteria

/-!
# Lifting valuative squares to a chart after an extension

## Main results

* `AlgebraicGeometry.Space.exists_dominatingExtension_lift_of_isFlat_of_isSurjective`: after an
  extension of its valuation ring, the point of `Y` in a valuative square lifts along a flat
  surjective chart of `Y`.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- If `Spec T` is in the site and there is an injective map of sets `R → T`, then
`Spec R` is in the site. -/
theorem spec_mem_of_injective
    (B : AlgebraicGeometry.BigFppfSite.{u}) {R T : Type u} [CommRing R] [CommRing T]
    (hT : B.Contains (Spec (.of T))) (i : R → T) (hi : Function.Injective i) :
    B.Contains (Spec (.of R)) := by
  change (Spec (.of R)).size < B.cutoff
  change (Spec (.of T)).size < B.cutoff at hT
  rw [Scheme.size_Spec] at hT ⊢
  exact lt_of_le_of_lt (max_le_max_left _ (Cardinal.mk_le_of_injective hi)) hT

/-- If `Spec R` is in the site and there is a surjective map of sets `R → T`, then
`Spec T` is in the site. -/
theorem spec_mem_of_surjective
    (B : AlgebraicGeometry.BigFppfSite.{u}) {R T : Type u} [CommRing R] [CommRing T]
    (hR : B.Contains (Spec (.of R))) (i : R → T) (hi : Function.Surjective i) :
    B.Contains (Spec (.of T)) := by
  classical
  exact spec_mem_of_injective B hR (Function.surjInv hi) (Function.injective_surjInv hi)

/-- If `Spec R` is in the site, then so is the spectrum of its field of fractions. -/
theorem spec_fractionRing_mem
    (B : AlgebraicGeometry.BigFppfSite.{u}) {R K : Type u}
    [CommRing R] [CommRing K] [Algebra R K] [IsFractionRing R K]
    (hR : B.Contains (Spec (.of R))) : B.Contains (Spec (.of K)) := by
  change (Spec (.of K)).size < B.cutoff
  change (Spec (.of R)).size < B.cutoff at hR
  simpa only [Scheme.size_Spec, IsFractionRing.cardinalMk R K] using hR

/-- The morphism `Spec K ⟶ Spec R` of a valuative square, in the site. -/
noncomputable abbrev specializationArrow
    {B : AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y : (AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : X ⟶ Y} (q : ValuativeSquare f) :=
  (Over.homMk (ObjectProperty.homMk
    (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)))) :
    siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base) ⟶
    siteObject B S hS q.ring_mem q.base)

/-- A commutative square of rings gives a commutative square of spectra. -/
theorem specMap_comm {R K A L : Type u} [CommRing R] [CommRing K] [CommRing A] [CommRing L]
    {a : R →+* K} {j : K →+* L} {i : R →+* A} {l : A →+* L} (h : l.comp i = j.comp a) :
    Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom a) =
      Spec.map (CommRingCat.ofHom l) ≫ Spec.map (CommRingCat.ofHom i) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun k ↦ Spec.map (CommRingCat.ofHom k)) h.symm

/-- The extension of a valuative square with ring `R` and field `K` given by a local homomorphism
from `R` to a valuation ring `A` and a compatible one from `K` to the field of fractions of `A`. -/
noncomputable def dominatingExtensionOfRingHom
    {B : AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y : (AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : X ⟶ Y} (q : ValuativeSquare f)
    {A L : Type u} [CommRing A] [IsDomain A] [ValuationRing A]
    [Field L] [Algebra A L] [IsFractionRing A L]
    (hA : B.Contains (Spec (.of A))) (hL : B.Contains (Spec (.of L)))
    (i : q.R →+* A) (j : q.K →+* L) (hi : IsLocalHom i)
    (hij : (algebraMap A L).comp i = j.comp (algebraMap q.R q.K)) :
    q.DominatingExtension := by
  let base := Spec.map (CommRingCat.ofHom i) ≫ q.base
  let a : siteObject B S hS hA base ⟶ siteObject B S hS q.ring_mem q.base :=
    siteObjectSpecMap i rfl
  have hb : Spec.map (CommRingCat.ofHom j) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base) =
      Spec.map (CommRingCat.ofHom (algebraMap A L)) ≫ base := by
    rw [← Category.assoc, specMap_comm hij, Category.assoc]
  let b : siteObject B S hS hL
      (Spec.map (CommRingCat.ofHom (algebraMap A L)) ≫ base) ⟶
      siteObject B S hS q.field_mem
        (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base) :=
    Over.homMk (ObjectProperty.homMk (Spec.map (CommRingCat.ofHom j)))
      (B.inclusion.map_injective hb)
  let c := siteObjectSpecMap (hS := hS) (hA := hA) (hA' := hL) (b := base) (algebraMap A L) rfl
  have hc : b ≫ specializationArrow q = c ≫ a :=
    Over.OverMorphism.ext (B.inclusion.map_injective (specMap_comm hij))
  exact {
    square := {
      R := A, K := L, ring_mem := hA, field_mem := hL, base := base
      generic := yoneda.map b ≫ q.generic
      special := yoneda.map a ≫ q.special
      comm := by
        rw [Category.assoc, q.comm, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
        exact congrArg (fun k ↦ yoneda.map k ≫ q.special) hc
    }
    ringMap := i, fieldMap := j, isLocalHom := hi, fraction_comm := hij
    base_comm := rfl
    genericOver := b, genericOver_left := rfl
    specialOver := a, specialOver_left := rfl, generic_comm := rfl, special_comm := rfl }

/-- Let `c : W ⟶ Y` be a flat surjective chart. The morphism `Spec R ⟶ Y` of a valuative square
lifts to `W` after a local extension of `R` by a valuation ring. -/
private theorem exists_valuationRing_lift
    {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    (q : ValuativeSquare f) (W : BigFppfOver B S hS)
    (c : yoneda.obj W ⟶ Y) (hc : IsFlat B S hS c) (hcs : IsSurjective B S hS c) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A) (i : q.R →+* A)
      (hA : B.Contains (Spec (.of A))), Function.Injective i ∧ IsLocalHom i ∧
        ∃ l : yoneda.obj (siteObject B S hS hA (Spec.map (CommRingCat.ofHom i) ≫ q.base)) ⟶
            yoneda.obj W,
          l ≫ c = yoneda.map (siteObjectSpecMap (hA := q.ring_mem) (hA' := hA) i rfl) ≫
            q.special := by
  let T := siteObject B S hS q.ring_mem q.base
  let p : FieldValuedPoint B S hS (yoneda.obj T) := {
    carrier := IsLocalRing.ResidueField q.R
    contained := spec_mem_of_surjective B q.ring_mem (IsLocalRing.residue q.R)
      IsLocalRing.residue_surjective
    toBase := Spec.map (CommRingCat.ofHom (IsLocalRing.residue q.R)) ≫ q.base
    value := Over.homMk (ObjectProperty.homMk
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue q.R)))) }
  obtain ⟨A, _, _, _, i, hi, V, eV, j, l, hj, hl⟩ :=
    exists_valuationRing_extension_lift_of_isFlat q.R (isAlgebraicSpace_yoneda B S hS W) hY
      c hc T (Iso.refl _) q.special p
      (by exact IsLocalRing.comap_closedPoint (IsLocalRing.residue q.R)) (hcs _)
  have hA : B.Contains (Spec (.of A)) := (Scheme.size_congr eV).symm.trans_lt V.left.2
  have hinv : eV.inv ≫ (BigFppfOver.toScheme B S hS).map j = Spec.map (CommRingCat.ofHom i) := by
    rw [(Category.comp_id _).symm.trans hj]
    simp
  have hb : eV.inv ≫ B.inclusion.map V.hom = Spec.map (CommRingCat.ofHom i) ≫ q.base := by
    rw [← hinv, Category.assoc]
    exact congrArg (eV.inv ≫ ·) (congrArg B.inclusion.map j.w).symm
  let v : siteObject B S hS hA (Spec.map (CommRingCat.ofHom i) ≫ q.base) ⟶ V :=
    Over.homMk (ObjectProperty.homMk eV.inv) (B.inclusion.map_injective hb)
  have hv : v ≫ j = siteObjectSpecMap i rfl :=
    Over.OverMorphism.ext (B.inclusion.map_injective hinv)
  exact ⟨A, _, inferInstance, inferInstance, i, hA, hi.1, hi.2, yoneda.map v ≫ l, by
    rw [Category.assoc, hl, ← Category.assoc, ← yoneda.map_comp, hv]⟩

/-- Let `f : X ⟶ Y` be a morphism to an algebraic space and `c : W ⟶ Y` a flat surjective chart.
Every valuative square for `f` has an extension whose morphism to `Y` lifts to `W`. -/
theorem exists_dominatingExtension_lift_of_isFlat_of_isSurjective
    (B : AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : AlgebraicGeometry.IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    (q : ValuativeSquare f) (W : AlgebraicGeometry.BigFppfOver B S hS)
    (c : yoneda.obj W ⟶ Y) (hc : IsFlat B S hS c) (hcs : IsSurjective B S hS c) :
    ∃ (e : q.DominatingExtension)
      (l : yoneda.obj (siteObject B S hS e.square.ring_mem e.square.base) ⟶ yoneda.obj W),
      l ≫ c = e.square.special := by
  obtain ⟨A, _, _, _, i, hA, hinj, hloc, l, hl⟩ := exists_valuationRing_lift hY q W c hc hcs
  let L := FractionRing A
  let kmap : q.K →+* L := IsFractionRing.lift (A := q.R) (K := q.K)
    (g := (algebraMap A L).comp i) ((IsFractionRing.injective A L).comp hinj)
  have hkmap : (algebraMap A L).comp i = kmap.comp (algebraMap q.R q.K) := by
    ext x
    exact (IsFractionRing.lift_algebraMap (K := q.K)
      (g := (algebraMap A L).comp i) ((IsFractionRing.injective A L).comp hinj) x).symm
  let e := dominatingExtensionOfRingHom q hA (spec_fractionRing_mem B hA) i kmap hloc hkmap
  exact ⟨e, l, hl.trans e.special_comm.symm⟩

end AlgebraicGeometry.Space

end
