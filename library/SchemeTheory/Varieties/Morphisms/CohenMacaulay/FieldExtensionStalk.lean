/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/FieldExtensionStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.FieldToResidue
public import SchemeTheory.MoreOnMorphisms.AffineBaseChange

/-!
# Local rings after extension of the ground field

Let `K / k` be an extension of fields, let `X` be a scheme over `k` and let `Y` be its base change
to `K`.  At a point `y` of `Y` over `x`, the local ring of `Y` is the localization of
`𝒪_{X,x} ⊗_k K` at the prime ideal given by the map to `κ(y)`.

## Main definitions

* `AlgebraicGeometry.stalkBaseChangeRing`: the ring `𝒪_{X,x} ⊗_k K`, as a pushout.
* `AlgebraicGeometry.residueBaseChangeRing`: the ring `κ(x) ⊗_k K`, as a pushout.
* `AlgebraicGeometry.stalkBaseChangePrime`: the inverse image in `𝒪_{X,x} ⊗_k K` of an ideal of
  `κ(x) ⊗_k K`.
* `AlgebraicGeometry.stalkBaseChangeResidueMap`: the map `𝒪_{X,x} ⊗_k K ⟶ κ(x) ⊗_k K`.
* `AlgebraicGeometry.residueBaseChangeToResidueField`: the map `κ(x) ⊗_k K ⟶ κ(y)`.
* `AlgebraicGeometry.stalkBaseChangeToStalk`: the map `𝒪_{X,x} ⊗_k K ⟶ 𝒪_{Y,y}`.

## Main results

* `AlgebraicGeometry.isLocalization_stalkBaseChangePrime`,
  `AlgebraicGeometry.stalkOfBaseChange_isLocalization`: the local ring of `Y` at `y` is the
  localization of `𝒪_{X,x} ⊗_k K` at the inverse image of the kernel of `κ(x) ⊗_k K ⟶ κ(y)`.

## References

* [Stacks Project, Tag 0C4Y](https://stacks.math.columbia.edu/tag/0C4Y)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The tensor product `𝒪_{X,x} ⊗_k K`, as a pushout of commutative rings. -/
noncomputable def stalkBaseChangeRing {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X) : CommRingCat :=
  pushout (fieldToStalk f x) (CommRingCat.ofHom (algebraMap k K : k →+* K))

/-- The tensor product `κ(x) ⊗_k K`, as a pushout of commutative rings. -/
noncomputable def residueBaseChangeRing {k K : Type u}
    [Field k] [Field K] [Algebra k K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (x : X) : CommRingCat :=
  pushout (fieldToResidue f x) (CommRingCat.ofHom (algebraMap k K : k →+* K))

/-- The inverse image in `𝒪_{X,x} ⊗_k K` of an ideal `p₀` of `κ(x) ⊗_k K` under a homomorphism `θ`.
-/
noncomputable def stalkBaseChangePrime {k K : Type u}
    [Field k] [Field K] [Algebra k K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (x : X)
    (θ : stalkBaseChangeRing (K := K) f x ⟶ residueBaseChangeRing (K := K) f x)
    (p₀ : Ideal (residueBaseChangeRing (K := K) f x)) :
    Ideal (stalkBaseChangeRing (K := K) f x) :=
  Ideal.comap θ.hom p₀

/-- For a morphism `g : Z ⟶ X` of schemes over `k`, the composite `k ⟶ 𝒪_{X,g(z)} ⟶ 𝒪_{Z,z}` is the
structural map of `Z`. -/
private lemma fieldToStalk_natural {k : Type u} [Field k] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (g : Z ⟶ X) (z : Z) :
    fieldToStalk f (g z) ≫ g.stalkMap z = fieldToStalk (g ≫ f) z := by
  have hz : g z ∈ (⊤ : X.Opens) := by simp
  change (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
      (X.presheaf.germ ⊤ (g z) hz ≫ g.stalkMap z) =
    (Scheme.ΓSpecIso (.of k)).inv ≫ (g ≫ f).appTop ≫ Z.presheaf.germ ⊤ z trivial
  rw [Scheme.Hom.germ_stalkMap (f := g) ⊤ z hz, Scheme.Hom.comp_appTop]
  simp [Category.assoc]

/-- For the spectrum of a field extension viewed over the smaller field, the structural map
factors through the extension. -/
private lemma fieldToStalk_specMap (k K : Type u) [Field k] [Field K]
    [Algebra k K] (z : Spec (.of K)) :
    fieldToStalk (Spec.map (CommRingCat.ofHom (algebraMap k K))) z =
      CommRingCat.ofHom (algebraMap k K) ≫ fieldToStalk (𝟙 (Spec (.of K))) z := by
  simp [fieldToStalk]

/-- The structural map from the ground field to a stalk of a base change along a field extension
is the structural map of the original scheme at the image point, followed by the map on stalks. -/
lemma fieldToStalk_comp_stalkMap_fst {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X)
    (y : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}))
    (hy : (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base y = x) :
    fieldToStalk f x ≫ (X.presheaf.stalkCongr (.of_eq hy.symm)).hom ≫
        (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).stalkMap y =
      CommRingCat.ofHom (algebraMap k K : k →+* K) ≫
        fieldToStalk (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) y := by
  subst hy
  simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
    Category.id_comp]
  calc
    fieldToStalk f ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) y) ≫
          (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).stalkMap y =
        fieldToStalk (pullback.fst f
          (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≫ f) y :=
      fieldToStalk_natural f _ y
    _ = fieldToStalk (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k K))) y := by rw [pullback.condition]
    _ = fieldToStalk (Spec.map (CommRingCat.ofHom (algebraMap k K)))
          ((pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) y) ≫
            (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).stalkMap y :=
      (fieldToStalk_natural _ _ _).symm
    _ = (CommRingCat.ofHom (algebraMap k K) ≫ fieldToStalk (𝟙 (Spec (.of K)))
          ((pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) y)) ≫
            (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).stalkMap y := by
      rw [fieldToStalk_specMap]
    _ = CommRingCat.ofHom (algebraMap k K : k →+* K) ≫
          fieldToStalk (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) y := by
      simpa only [Category.assoc, Category.comp_id] using
        congrArg (fun q ↦ CommRingCat.ofHom (algebraMap k K : k →+* K) ≫ q)
          (fieldToStalk_natural (𝟙 (Spec (.of K)))
            (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) y)

/-- The structural map from the ground field to a residue field of a base change along a field
extension is the structural map of the original scheme at the image point, followed by the map
on residue fields. -/
lemma fieldToResidue_comp_residueFieldMap_fst {k K : Type u} [Field k] [Field K]
    [Algebra k K] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X)
    (y : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}))
    (hy : (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base y = x) :
    fieldToResidue f x ≫ (X.residueFieldCongr hy.symm).hom ≫
        (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).residueFieldMap y =
      CommRingCat.ofHom (algebraMap k K : k →+* K) ≫
        fieldToResidue (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) y := by
  have hstalk := fieldToStalk_comp_stalkMap_fst f x y hy
  subst hy
  simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
    Category.id_comp] at hstalk
  simp only [Scheme.residueFieldCongr_refl, Iso.refl_hom, Category.id_comp, fieldToResidue,
    Category.assoc]
  rw [Scheme.residue_residueFieldMap, ← Category.assoc, hstalk, Category.assoc]

/-- The map `𝒪_{X,x} ⊗_k K ⟶ κ(x) ⊗_k K` induced by the residue map at `x`. -/
noncomputable def stalkBaseChangeResidueMap {k K : Type u} [Field k] [Field K]
    [Algebra k K] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X) :
    stalkBaseChangeRing (K := K) f x ⟶ residueBaseChangeRing (K := K) f x :=
  pushout.desc
    (X.residue x ≫ pushout.inl (fieldToResidue f x)
      (CommRingCat.ofHom (algebraMap k K : k →+* K)))
    (pushout.inr (fieldToResidue f x) (CommRingCat.ofHom (algebraMap k K : k →+* K)))
    (by
      change fieldToResidue f x ≫
          pushout.inl (fieldToResidue f x)
            (CommRingCat.ofHom (algebraMap k K : k →+* K)) = _
      exact pushout.condition)

/-- The map `κ(x) ⊗_k K ⟶ κ(y)` determined by a point `y` of the base change lying over `x`. -/
noncomputable def residueBaseChangeToResidueField {k K : Type u} [Field k] [Field K]
    [Algebra k K] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X)
    (y : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}))
    (hy : (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base y = x) :
    residueBaseChangeRing (K := K) f x ⟶
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}).residueField y :=
  pushout.desc
    ((X.residueFieldCongr hy.symm).hom ≫
      (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).residueFieldMap y)
    (fieldToResidue (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) y)
    (fieldToResidue_comp_residueFieldMap_fst f x y hy)

/-- The map `𝒪_{X,x} ⊗_k K ⟶ 𝒪_{Y,y}` determined by a point `y` of the base change lying
over `x`. -/
noncomputable def stalkBaseChangeToStalk {k K : Type u} [Field k] [Field K]
    [Algebra k K] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X)
    (y : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}))
    (hy : (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base y = x) :
    stalkBaseChangeRing (K := K) f x ⟶
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
        : Scheme.{u}).presheaf.stalk y :=
  pushout.desc
    ((X.presheaf.stalkCongr (.of_eq hy.symm)).hom ≫
      (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).stalkMap y)
    (fieldToStalk (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) y)
    (fieldToStalk_comp_stalkMap_fst f x y hy)

/-- On the stalk factor, the map to the residue-field base change is the residue map. -/
@[simp]
lemma inl_comp_stalkBaseChangeResidueMap {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X) :
    pushout.inl (fieldToStalk f x) (CommRingCat.ofHom (algebraMap k K : k →+* K)) ≫
        stalkBaseChangeResidueMap (K := K) f x =
      X.residue x ≫ pushout.inl (fieldToResidue f x)
        (CommRingCat.ofHom (algebraMap k K : k →+* K)) :=
  pushout.inl_desc _ _ _

/-- On the extension-field factor, the map to the residue-field base change is the identity. -/
@[simp]
lemma inr_comp_stalkBaseChangeResidueMap {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X) :
    pushout.inr (fieldToStalk f x) (CommRingCat.ofHom (algebraMap k K : k →+* K)) ≫
        stalkBaseChangeResidueMap (K := K) f x =
      pushout.inr (fieldToResidue f x) (CommRingCat.ofHom (algebraMap k K : k →+* K)) :=
  pushout.inr_desc _ _ _

/-- On the residue-field factor, the map to `κ(y)` is the map on residue fields. -/
@[simp]
lemma inl_comp_residueBaseChangeToResidueField {k K : Type u} [Field k] [Field K]
    [Algebra k K] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X)
    (y : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}))
    (hy : (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base y = x) :
    pushout.inl (fieldToResidue f x) (CommRingCat.ofHom (algebraMap k K : k →+* K)) ≫
        residueBaseChangeToResidueField f x y hy =
      (X.residueFieldCongr hy.symm).hom ≫
        (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).residueFieldMap y :=
  pushout.inl_desc _ _ _

/-- On the extension-field factor, the map to `κ(y)` is the structural map of the second
projection. -/
@[simp]
lemma inr_comp_residueBaseChangeToResidueField {k K : Type u} [Field k] [Field K]
    [Algebra k K] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X)
    (y : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}))
    (hy : (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base y = x) :
    pushout.inr (fieldToResidue f x) (CommRingCat.ofHom (algebraMap k K : k →+* K)) ≫
        residueBaseChangeToResidueField f x y hy =
      fieldToResidue (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) y :=
  pushout.inr_desc _ _ _

/-- On the stalk factor, the map to `𝒪_{Y,y}` is the map on stalks. -/
@[simp]
lemma inl_comp_stalkBaseChangeToStalk {k K : Type u} [Field k] [Field K]
    [Algebra k K] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X)
    (y : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}))
    (hy : (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base y = x) :
    pushout.inl (fieldToStalk f x) (CommRingCat.ofHom (algebraMap k K : k →+* K)) ≫
        stalkBaseChangeToStalk f x y hy =
      (X.presheaf.stalkCongr (.of_eq hy.symm)).hom ≫
        (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).stalkMap y :=
  pushout.inl_desc _ _ _

/-- On the extension-field factor, the map to `𝒪_{Y,y}` is the structural map of the second
projection. -/
@[simp]
lemma inr_comp_stalkBaseChangeToStalk {k K : Type u} [Field k] [Field K]
    [Algebra k K] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X)
    (y : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}))
    (hy : (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base y = x) :
    pushout.inr (fieldToStalk f x) (CommRingCat.ofHom (algebraMap k K : k →+* K)) ≫
        stalkBaseChangeToStalk f x y hy =
      fieldToStalk (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) y :=
  pushout.inr_desc _ _ _

/-- The composites `𝒪_{X,x} ⊗_k K ⟶ κ(x) ⊗_k K ⟶ κ(y)` and `𝒪_{X,x} ⊗_k K ⟶ 𝒪_{Y,y} ⟶ κ(y)`
agree. -/
lemma stalkBaseChangeResidueMap_comp_residueBaseChangeToResidueField {k K : Type u}
    [Field k] [Field K] [Algebra k K] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X)
    (y : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}))
    (hy : (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base y = x) :
    stalkBaseChangeResidueMap (K := K) f x ≫ residueBaseChangeToResidueField f x y hy =
      stalkBaseChangeToStalk f x y hy ≫
        (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}).residue y := by
  have hres : X.residue x ≫ (X.residueFieldCongr hy.symm).hom ≫
      (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).residueFieldMap y =
      ((X.presheaf.stalkCongr (.of_eq hy.symm)).hom ≫
        (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).stalkMap y) ≫
          (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
            : Scheme.{u}).residue y := by
    rw [← Category.assoc, Scheme.residue_residueFieldCongr, Category.assoc,
      Scheme.residue_residueFieldMap, Category.assoc]
  apply pushout.hom_ext
  · exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ residueBaseChangeToResidueField f x y hy)
        (inl_comp_stalkBaseChangeResidueMap (K := K) f x)).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg (X.residue x ≫ ·) (inl_comp_residueBaseChangeToResidueField f x y hy)).trans <|
      hres.trans <|
      (congrArg (· ≫ _) (inl_comp_stalkBaseChangeToStalk f x y hy).symm).trans
        (Category.assoc _ _ _)
  · exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ residueBaseChangeToResidueField f x y hy)
        (inr_comp_stalkBaseChangeResidueMap (K := K) f x)).trans <|
      (inr_comp_residueBaseChangeToResidueField f x y hy).trans <|
      (congrArg (· ≫ _) (inr_comp_stalkBaseChangeToStalk f x y hy).symm).trans
        (Category.assoc _ _ _)

/-- Let `θ`, `ψ`, `φ` be homomorphisms `𝒪_{X,x} ⊗_k K ⟶ κ(x) ⊗_k K ⟶ κ(y)` and
`𝒪_{X,x} ⊗_k K ⟶ 𝒪_{Y,y}` such that `φ` is the canonical map on both factors and `θ ≫ ψ` is `φ`
followed by the residue map.  Then `φ` is the localization at the inverse image under `θ` of the
kernel of `ψ`. -/
lemma isLocalization_stalkBaseChangePrime {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X)
    (y : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}))
    (hy : (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base y = x)
    (θ : stalkBaseChangeRing (K := K) f x ⟶ residueBaseChangeRing (K := K) f x)
    (ψ : residueBaseChangeRing (K := K) f x ⟶
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}).residueField y)
    (φ : stalkBaseChangeRing (K := K) f x ⟶
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
        : Scheme.{u}).presheaf.stalk y)
    (hφl : pushout.inl (fieldToStalk f x)
        (CommRingCat.ofHom (algebraMap k K : k →+* K)) ≫ φ =
      (X.presheaf.stalkCongr (.of_eq hy.symm)).hom ≫
        (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).stalkMap y)
    (hφr : pushout.inr (fieldToStalk f x)
        (CommRingCat.ofHom (algebraMap k K : k →+* K)) ≫ φ =
      fieldToStalk (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) y)
    (hcomm : θ ≫ ψ = φ ≫
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}).residue y) :
    letI : Algebra (stalkBaseChangeRing (K := K) f x)
        ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
          : Scheme.{u}).presheaf.stalk y) := φ.hom.toAlgebra
    let p₀ := RingHom.ker ψ.hom
    let p := stalkBaseChangePrime f x θ p₀
    letI : p₀.IsPrime := RingHom.ker_isPrime _
    letI : p.IsPrime := Ideal.comap_isPrime _ _
    IsLocalization.AtPrime ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
      : Scheme.{u}).presheaf.stalk y) p := by
  subst hy
  simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
    Category.id_comp] at hφl
  obtain ⟨φ₀, hφ₀l, hφ₀r, hAt⟩ := stalkBaseChange_isLocalization k K X f y
  obtain rfl : φ = φ₀ := pushout.hom_ext (hφl.trans hφ₀l.symm) (hφr.trans hφ₀r.symm)
  have hprime : stalkBaseChangePrime f _ θ (RingHom.ker ψ.hom) =
      Ideal.comap φ.hom (IsLocalRing.maximalIdeal _) :=
    Ideal.ext fun z ↦ (congrArg (· = 0) (congr($hcomm z))).to_iff.trans
      (IsLocalRing.residue_eq_zero_iff (φ.hom z))
  have : (RingHom.ker ψ.hom).IsPrime := RingHom.ker_isPrime _
  have : (stalkBaseChangePrime f _ θ (RingHom.ker ψ.hom)).IsPrime := Ideal.comap_isPrime _ _
  have hcompl : (stalkBaseChangePrime f _ θ (RingHom.ker ψ.hom)).primeCompl =
      (Ideal.comap φ.hom (IsLocalRing.maximalIdeal _)).primeCompl :=
    Submonoid.ext fun z ↦ not_congr (hprime ▸ Iff.rfl)
  let _ : Algebra (stalkBaseChangeRing (K := K) f _)
      ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
        : Scheme.{u}).presheaf.stalk y) := φ.hom.toAlgebra
  change IsLocalization (stalkBaseChangePrime f _ θ (RingHom.ker ψ.hom)).primeCompl _
  rw [hcompl]
  exact hAt

/-- **Stacks Project, Tag 0C4Y** (description of the local ring). The local ring at a point `y` over
`x` of a base change by a field extension `K / k` is the localization of `𝒪_{X,x} ⊗_k K` at the
inverse image of the kernel of `κ(x) ⊗_k K ⟶ κ(y)`. -/
@[stacks 0C4Y "localization_description"]
theorem stalkOfBaseChange_isLocalization
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X)
    (y : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}))
    (hy : (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base y = x) :
    let Y := (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u})
    let A := stalkBaseChangeRing (K := K) f x
    let B := residueBaseChangeRing (K := K) f x
    ∃ θ : A ⟶ B, ∃ ψ : B ⟶ Y.residueField y, ∃ φ : A ⟶ Y.presheaf.stalk y,
      pushout.inl (fieldToStalk f x)
          (CommRingCat.ofHom (algebraMap k K : k →+* K)) ≫ θ =
        X.residue x ≫ pushout.inl (fieldToResidue f x)
          (CommRingCat.ofHom (algebraMap k K : k →+* K)) ∧
      pushout.inr (fieldToStalk f x)
          (CommRingCat.ofHom (algebraMap k K : k →+* K)) ≫ θ =
        pushout.inr (fieldToResidue f x)
          (CommRingCat.ofHom (algebraMap k K : k →+* K)) ∧
      pushout.inl (fieldToResidue f x)
          (CommRingCat.ofHom (algebraMap k K : k →+* K)) ≫ ψ =
        (X.residueFieldCongr hy.symm).hom ≫
          (pullback.fst f (Spec.map
            (CommRingCat.ofHom (algebraMap k K)))).residueFieldMap y ∧
      pushout.inr (fieldToResidue f x)
          (CommRingCat.ofHom (algebraMap k K : k →+* K)) ≫ ψ =
        fieldToResidue
          (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) y ∧
      pushout.inl (fieldToStalk f x)
          (CommRingCat.ofHom (algebraMap k K : k →+* K)) ≫ φ =
        (X.presheaf.stalkCongr (.of_eq hy.symm)).hom ≫
          (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).stalkMap y ∧
      pushout.inr (fieldToStalk f x)
          (CommRingCat.ofHom (algebraMap k K : k →+* K)) ≫ φ =
        fieldToStalk
          (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) y ∧
      θ ≫ ψ = φ ≫ Y.residue y ∧
      letI : Algebra A (Y.presheaf.stalk y) := φ.hom.toAlgebra
      let p₀ := RingHom.ker ψ.hom
      let p := stalkBaseChangePrime f x θ p₀
      letI : p₀.IsPrime := RingHom.ker_isPrime _
      letI : p.IsPrime := Ideal.comap_isPrime _ _
      IsLocalization.AtPrime (Y.presheaf.stalk y) p :=
  ⟨stalkBaseChangeResidueMap (K := K) f x, residueBaseChangeToResidueField f x y hy,
    stalkBaseChangeToStalk f x y hy, inl_comp_stalkBaseChangeResidueMap (K := K) f x,
    inr_comp_stalkBaseChangeResidueMap (K := K) f x,
    inl_comp_residueBaseChangeToResidueField f x y hy,
    inr_comp_residueBaseChangeToResidueField f x y hy,
    inl_comp_stalkBaseChangeToStalk f x y hy, inr_comp_stalkBaseChangeToStalk f x y hy,
    stalkBaseChangeResidueMap_comp_residueBaseChangeToResidueField f x y hy,
    isLocalization_stalkBaseChangePrime f x y hy _ _ _
      (inl_comp_stalkBaseChangeToStalk f x y hy) (inr_comp_stalkBaseChangeToStalk f x y hy)
      (stalkBaseChangeResidueMap_comp_residueBaseChangeToResidueField f x y hy)⟩

end AlgebraicGeometry

end
