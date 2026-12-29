/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinSchemes/FieldExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.StructureSheaf
public import Preliminaries.MoreOnAlgebra.Dualizing.FlatLocalGorenstein
public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinFieldExtension
public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinLocalization
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.Defs.Dimension.NoetherianFibre
public import SchemeTheory.Varieties.Geometrically.FaithfullyFlatStalk
public import SchemeTheory.Varieties.Geometrically.RegularNoetherian
public import SchemeTheory.Varieties.RationalMap.MaximalIdealFieldChange

/-!
# Gorenstein local rings after extension of the ground field

Let `X` be a scheme over a field `k`. Gorensteinness of the local ring at a point is
unchanged on passing to a point above it after extending the ground field. For a locally
Noetherian scheme the extension is required to be finitely generated, while for a scheme
locally of finite type over `k` the field extension may be arbitrary.

## Main results

* `AlgebraicGeometry.isGorensteinLocalRing_stalk_iff_of_locallyOfFiniteType` treats an arbitrary
  field extension when the scheme is locally of finite type over the ground field.

## Implementation notes

The base change is the categorical pullback of the structure morphism along
`Spec K ⟶ Spec k`, and a point upstairs lies over `x` when its image under the first
pullback projection is `x`. A finitely generated extension of fields is expressed by
`Algebra.EssFiniteType`; this is the essentially-finite-type condition appropriate to
generation as a field rather than generation as a `k`-algebra.

The two assertions in the source are independent and are stated separately.

In both cases the stalk map `𝒪_{X,x} → 𝒪_{Y,y}` of the first projection is faithfully flat,
so the criterion for a flat local homomorphism (Tag 0BJL) reduces the statement to
Gorensteinness of the special fibre `𝒪_{Y,y} / 𝔪_x 𝒪_{Y,y}`. That special fibre is a
localization of `κ(x) ⊗_k κ(y')`, where `y'` is the image of `y` in `Spec K`, so it suffices
to know that this tensor product of fields is Gorenstein. The two statements differ only in
which of the two factors is a finitely generated extension of `κ(x) ∩ κ(y') = k`: for the first
it is `κ(y')`, because `K / k` is finitely generated, and for the second it is `κ(x)`, because
`X` is locally of finite type over `k`.

## References

* [Stacks Project, Tag 0C03](https://stacks.math.columbia.edu/tag/0C03)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- Essential finiteness of an extension of fields is transported along isomorphisms of the
source and the target which are compatible with the two structure maps. -/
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

/-- For a triplet of points of a pullback of schemes, the tensor product of the two residue
fields over the residue field of the base is Noetherian and Gorenstein, provided the extension
on one of the two factors is finitely generated. -/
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
  let i : A →+* C := T.tensorInl.hom
  let j : B →+* C := T.tensorInr.hom
  let : Algebra F A := a.toAlgebra
  let : Algebra F B := b.toAlgebra
  let : Algebra A C := i.toAlgebra
  let : Algebra B C := j.toAlgebra
  let : Algebra F C := (i.comp a).toAlgebra
  have : IsScalarTower F A C := IsScalarTower.of_algebraMap_eq' rfl
  have hp0 : IsPushout (CommRingCat.ofHom a) (CommRingCat.ofHom b)
      T.tensorInl T.tensorInr := by
    simpa [F, A, B, C, a, b,
      Scheme.Pullback.Triplet.tensor, Scheme.Pullback.Triplet.tensorInl,
      Scheme.Pullback.Triplet.tensorInr, CommRingCat.of_carrier] using
      (IsPushout.of_hasPushout
        (CommRingCat.ofHom a) (CommRingCat.ofHom b))
  have : IsScalarTower F B C := IsScalarTower.of_algebraMap_eq' (by
    ext z
    change (i.comp a) z = (j.comp b) z
    exact congrArg (fun q : CommRingCat.Hom (CommRingCat.of F) T.tensor => q.hom z) hp0.w)
  have hp : IsPushout
      (CommRingCat.ofHom (algebraMap F A)) (CommRingCat.ofHom (algebraMap F B))
      (CommRingCat.ofHom (algebraMap A C)) (CommRingCat.ofHom (algebraMap B C)) := by
    convert hp0 using 1
  have : Algebra.IsPushout F A B C := (CommRingCat.isPushout_iff_isPushout).mp hp
  rcases h with h | h
  · have : Algebra.EssFiniteType F A := by simpa [F, A, a] using h
    have : Algebra.IsPushout F B A C :=
      (Algebra.IsPushout.comm F A B C).mp inferInstance
    have : IsNoetherianRing (B ⊗[F] A) := Algebra.EssFiniteType.isNoetherianRing B _
    let e : B ⊗[F] A ≃ₐ[B] C := Algebra.IsPushout.equiv F B A C
    have : IsNoetherianRing C := isNoetherianRing_of_ringEquiv (B ⊗[F] A) e.toRingEquiv
    exact ⟨inferInstance, Dualizing.isGorensteinRing_of_ringEquiv e.toRingEquiv
      (Dualizing.isGorensteinRing_tensorProduct_of_essFiniteType_fieldExtension
        (k := F) (R := B) (K := A) (Dualizing.IsRegularRing.isGorensteinRing B))⟩
  · have : Algebra.EssFiniteType F B := by simpa [F, B, b] using h
    have : IsNoetherianRing (A ⊗[F] B) := Algebra.EssFiniteType.isNoetherianRing A _
    let e : A ⊗[F] B ≃ₐ[A] C := Algebra.IsPushout.equiv F A B C
    have : IsNoetherianRing C := isNoetherianRing_of_ringEquiv (A ⊗[F] B) e.toRingEquiv
    exact ⟨inferInstance, Dualizing.isGorensteinRing_of_ringEquiv e.toRingEquiv
      (Dualizing.isGorensteinRing_tensorProduct_of_essFiniteType_fieldExtension
        (k := F) (R := A) (K := B) (Dualizing.IsRegularRing.isGorensteinRing A))⟩

/-- Gorensteinness of the stalk at a point of a base change is equivalent to that of the stalk
downstairs, once the tensor product of the residue fields of the point is Noetherian and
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

/-- **Stacks Project, Tag 0C03.** Gorensteinness of local rings is unchanged after an arbitrary
extension of the ground field when the scheme is locally of finite type over that field. -/
@[stacks 0C03 "arbitrary field extension for a locally finite type scheme"]
public theorem isGorensteinLocalRing_stalk_iff_of_locallyOfFiniteType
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
