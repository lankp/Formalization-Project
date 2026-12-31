/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinSchemes/FieldExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.EssFiniteType.TensorLocalization
public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinFieldExtension
public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinLocalization
public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinTransport
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Basic
public import SchemeTheory.Varieties.Geometrically.FaithfullyFlatStalk
public import SchemeTheory.Varieties.RationalMap.MaximalIdealFieldChange

/-!
# Gorenstein local rings and extension of the ground field

## Main results

* `AlgebraicGeometry.isGorensteinLocalRing_stalk_iff_of_locallyOfFiniteType`: for a scheme locally
  of finite type over a field, the local ring at a point is Gorenstein if and only if that at a
  point above it after an extension of the field is.

## References

* [Stacks Project, Tag 0C03](https://stacks.math.columbia.edu/tag/0C03)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- An extension of fields isomorphic to one that is essentially of finite type is essentially of
finite type. -/
private theorem essFiniteType_of_fieldEquivs
    {k F K L : Type u} [Field k] [Field F] [Field K] [Field L]
    (e : k ≃+* F) (q : K ≃+* L) [Algebra k K]
    (h : Algebra.EssFiniteType k K) (b : F →+* L)
    (he : b.comp (e : k →+* F) = q.toRingHom.comp (algebraMap k K)) :
    letI : Algebra F L := b.toAlgebra
    Algebra.EssFiniteType F L := by
  let : Algebra k F := e.toRingHom.toAlgebra
  let : Algebra F L := b.toAlgebra
  let : Algebra k L := (b.comp e.toRingHom).toAlgebra
  have : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq' rfl
  let qAlg : K ≃ₐ[k] L := AlgEquiv.ofRingEquiv (f := q) fun x ↦ (RingHom.congr_fun he x).symm
  let eAlg : k ≃ₐ[k] F := AlgEquiv.ofRingEquiv (f := e) (fun _ ↦ rfl)
  have : Algebra.EssFiniteType k F :=
    Algebra.EssFiniteType.of_surjective eAlg.toAlgHom eAlg.surjective
  exact (Algebra.EssFiniteType.comp_iff k F L).mp
    ((Algebra.EssFiniteType.iff_of_algEquiv qAlg).mp h)

/-- A pushout of field extensions of `F`, one of them finitely generated, is Noetherian and
Gorenstein. -/
private theorem isGorensteinRing_of_isPushout (F A B C : Type u) [Field F] [Field A] [Field B]
    [CommRing C] [Algebra F A] [Algebra F B] [Algebra A C] [Algebra B C] [Algebra F C]
    [IsScalarTower F A C] [IsScalarTower F B C] [Algebra.IsPushout F A B C]
    [Algebra.EssFiniteType F B] :
    ∃ hC : IsNoetherianRing C,
      letI : IsNoetherianRing C := hC
      Dualizing.IsGorensteinRing C := by
  have : IsNoetherianRing (A ⊗[F] B) := Algebra.EssFiniteType.isNoetherianRing A _
  let e : A ⊗[F] B ≃ₐ[A] C := Algebra.IsPushout.equiv F A B C
  have : IsNoetherianRing C := isNoetherianRing_of_ringEquiv (A ⊗[F] B) e.toRingEquiv
  exact ⟨inferInstance, Dualizing.isGorensteinRing_of_ringEquiv e.toRingEquiv
    (Dualizing.isGorensteinRing_tensorProduct_of_essFiniteType_fieldExtension
      (k := F) (R := A) (K := B) (Dualizing.IsRegularRing.isGorensteinRing A))⟩

/-- For points of a fibre product, the tensor product of the two residue fields over that of the
base is Noetherian and Gorenstein if one of the two extensions is finitely generated. -/
@[ega "IV 6.7.1.1" "more general"]
private theorem isGorensteinRing_pullbackTensor
    {X S Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (T : Scheme.Pullback.Triplet f g)
    (h : (letI := ((S.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x).hom.toAlgebra
      Algebra.EssFiniteType (S.residueField T.s) (X.residueField T.x)) ∨
      (letI := ((S.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y).hom.toAlgebra
      Algebra.EssFiniteType (S.residueField T.s) (Y.residueField T.y))) :
    ∃ hC : IsNoetherianRing (T.tensor : Type u),
      letI : IsNoetherianRing (T.tensor : Type u) := hC
      Dualizing.IsGorensteinRing (T.tensor : Type u) := by
  let F := S.residueField T.s
  let A := X.residueField T.x
  let B := Y.residueField T.y
  let C := (T.tensor : Type u)
  let a : F →+* A := ((S.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x).hom
  let b : F →+* B := ((S.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y).hom
  let : Algebra F A := a.toAlgebra
  let : Algebra F B := b.toAlgebra
  let : Algebra A C := T.tensorInl.hom.toAlgebra
  let : Algebra B C := T.tensorInr.hom.toAlgebra
  let : Algebra F C := (T.tensorInl.hom.comp a).toAlgebra
  have : IsScalarTower F A C := IsScalarTower.of_algebraMap_eq' rfl
  have hp : IsPushout (CommRingCat.ofHom a) (CommRingCat.ofHom b) T.tensorInl T.tensorInr :=
    IsPushout.of_hasPushout _ _
  have : IsScalarTower F B C :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hp.w)
  have : Algebra.IsPushout F A B C := CommRingCat.isPushout_iff_isPushout.mp hp
  rcases h with h | h
  · have : Algebra.EssFiniteType F A := h
    have : Algebra.IsPushout F B A C := (Algebra.IsPushout.comm F A B C).mp inferInstance
    exact isGorensteinRing_of_isPushout F B A C
  · have : Algebra.EssFiniteType F B := h
    exact isGorensteinRing_of_isPushout F A B C

/-- The local ring at a point of a base change along an extension of fields is Gorenstein if and
only if that at its image is, if the tensor product of the residue fields is Noetherian and
Gorenstein. -/
@[ega "IV 6.7.1.1" "more general"]
private theorem isGorensteinLocalRing_stalk_iff_of_isGorensteinRing_tensor
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsLocallyNoetherian X]
    (x' : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}))
    [IsLocallyNoetherian
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u})]
    (hT : ∃ hC : IsNoetherianRing
        (Scheme.Pullback.Triplet.ofPoint (f := f)
          (g := Spec.map (CommRingCat.ofHom (algebraMap k K))) x').tensor,
      letI : IsNoetherianRing
        (Scheme.Pullback.Triplet.ofPoint (f := f)
          (g := Spec.map (CommRingCat.ofHom (algebraMap k K))) x').tensor := hC
      Dualizing.IsGorensteinRing
        (Scheme.Pullback.Triplet.ofPoint (f := f)
          (g := Spec.map (CommRingCat.ofHom (algebraMap k K))) x').tensor) :
    Dualizing.IsGorensteinLocalRing
        (X.presheaf.stalk ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base
          x')) ↔
      Dualizing.IsGorensteinLocalRing
        ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}).presheaf.stalk
          x') := by
  let g := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  let A := X.presheaf.stalk (g.base x')
  let B := (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).presheaf.stalk x'
  let φ := (g.stalkMap x').hom
  obtain ⟨_, hTensor⟩ := hT
  have : IsNoetherianRing A := inferInstance
  have : IsNoetherianRing B := inferInstance
  let : Algebra A B := φ.toAlgebra
  have : Module.Flat A B := RingHom.flat_algebraMap_iff.mp
    (AlgebraicGeometry.faithfullyFlat_stalkMap_fieldExtension k K X f (g.base x') x' rfl).flat
  have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom φ)
  let I := (IsLocalRing.maximalIdeal A).map (algebraMap A B)
  have : Nontrivial (B ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr
      (IsLocalRing.map_maximalIdeal_lt_top (algebraMap A B)).ne
  have : IsLocalHom (Ideal.Quotient.mk I) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalRing (B ⧸ I) := IsLocalRing.of_surjective _ Ideal.Quotient.mk_surjective
  let p := RingHom.ker (Scheme.Pullback.ofPointTensor x').hom
  have : p.IsPrime := RingHom.ker_isPrime _
  have hQ : Dualizing.IsGorensteinLocalRing (B ⧸ I) :=
    Dualizing.isGorensteinLocalRing_of_ringEquiv
      (AlgebraicGeometry.specialFibreRingEquiv k K f x') (hTensor p)
  have hcrit := Dualizing.isGorensteinLocalRing_iff_of_flat A B
  exact ⟨fun hA ↦ hcrit.mpr ⟨hA, hQ⟩, fun hB ↦ (hcrit.mp hB).1⟩

/-- Let `X` be locally of finite type over a field `k`, `K` an extension of `k`, and `x'` a point of
the base change to `K` over `x`. The local ring at `x` is Gorenstein if and only if that at `x'`
is. -/
@[stacks 0C03 "arbitrary field extension for a locally finite type scheme"]
theorem isGorensteinLocalRing_stalk_iff_of_locallyOfFiniteType
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X)
    (x' : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}))
    (hx' : (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base x' = x) :
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    Dualizing.IsGorensteinLocalRing (X.presheaf.stalk x) ↔
      Dualizing.IsGorensteinLocalRing
        ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}).presheaf.stalk
          x') := by
  subst x
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let Y := pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  let : IsLocallyNoetherian Y :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f (Spec.map
      (CommRingCat.ofHom (algebraMap k K))))
  let qSpec := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let T := Scheme.Pullback.Triplet.ofPoint x'
  let F := (Spec (.of k)).residueField T.s
  let Ares := X.residueField T.x
  let e : (Spec (.of k)).residueField (f.base T.x) ≃+* F :=
    (Spec (.of k)).residueFieldCongr T.hx |>.commRingCatIsoToRingEquiv
  let a : F →+* Ares :=
    (f.residueFieldMap T.x).hom.comp (e.symm : _ →+* _)
  let : Algebra ((Spec (.of k)).residueField (f.base T.x)) Ares :=
    (f.residueFieldMap T.x).hom.toAlgebra
  have he : a.comp (e : _ →+* F) = (f.residueFieldMap T.x).hom := by
    ext z
    simp [a]
  have hfin : (let : Algebra ((Spec (.of k)).residueField (f.base T.x)) Ares :=
      (f.residueFieldMap T.x).hom.toAlgebra
      Algebra.EssFiniteType ((Spec (.of k)).residueField (f.base T.x)) Ares) :=
    residueField_essFiniteType_of_locallyOfFiniteType f T.x
  have hExt : (let : Algebra F Ares := a.toAlgebra; Algebra.EssFiniteType F Ares) :=
    essFiniteType_of_fieldEquivs e (RingEquiv.refl Ares) hfin a he
  have hT := isGorensteinRing_pullbackTensor f qSpec T (Or.inl hExt)
  exact isGorensteinLocalRing_stalk_iff_of_isGorensteinRing_tensor k K X f x' hT

end AlgebraicGeometry
