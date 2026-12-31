/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/UnionRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.QuasiCompactExtension
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.PowerTransitionChain
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionFunctor

/-!
# Representability of the functor `F` from that of the functors `F_d`

Let `S` be a scheme and `𝒜` a graded `𝒪_S`-algebra. The set `F_d(T)` consists of the quadruples
`(d, f, L, ψ)` up to strict equivalence, `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple`.
The functor `F` ([Stacks, Tag 01NX]) sends a quasi-compact scheme `T` to the union `F(T)` of the
sets `F_d(T)`, and any scheme to the limit over its quasi-compact opens. Let a scheme `X` be the
union of opens `U_d` that represent the functors `F_d`, compatibly with the transitions. Then `X`
represents `F`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F.limFunctor`: the functor `F` on all schemes.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.DegreeRepresentation`: a cover of `X` by opens that
  represent the functors `F_d`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.DegreeRepresentation.classify`: the morphism `W ⟶ X`
  of an element of `F(W)`, for `W` quasi-compact.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F.representableBy`: the representation of `F` by
  `X`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.DegreeRepresentation.classify_injective` and
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.DegreeRepresentation.classify_surjective`: the
  elements of `F(W)` correspond to the morphisms `W ⟶ X`.

## References

* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01NV](https://stacks.math.columbia.edu/tag/01NV)
* [Stacks Project, Tag 01NW](https://stacks.math.columbia.edu/tag/01NW)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace

open AlgebraicGeometry DCAG.RingedSpace

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S X : Scheme.{u}}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)}

/-- The functor `F` of [Stacks, Tag 01NX]: the union `F(T)` for a quasi-compact scheme `T`, and the
limit over the quasi-compact opens for any scheme.  It is the quasi-compact extension of
`F.functor A`. -/
@[stacks 01NX "the functor on all schemes"]
def F.limFunctor (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) :
    Scheme.{u}ᵒᵖ ⥤ Type (u + 1) :=
  Scheme.QcExtension.functor (F.functor A)

/-- The value of `F.limFunctor A` at `T`. -/
@[simp] theorem F.limFunctor_obj
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace))
    (T : Scheme.{u}ᵒᵖ) :
    (F.limFunctor A).obj T = Scheme.QcExtension (F.functor A) T.unop := rfl

/-- On a quasi-compact scheme `T`, the value of `F.limFunctor A` is `F(T)`. -/
def F.limEquiv (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace))
    (T : Scheme.{u}) (hT : CompactSpace T) :
    Scheme.QcExtension (F.functor A) T ≃ F A T :=
  Scheme.QcExtension.equivObj (F.functor A) T hT

/-- A cover of a scheme `X` by opens `U_d`, for `d ≥ 1`, with `U_d ≤ U_e` if `d` divides `e`, and
bijections of `F_d(W)` with the morphisms `W ⟶ U_d` for quasi-compact `W`, natural in `W` and
compatible with the transitions. -/
structure DegreeRepresentation
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace))
    (X : Scheme.{u}) where
  /-- The open `U_d` of `X`. -/
  opens : ℤ → X.Opens
  /-- The opens `U_d` for `d ≥ 1` cover `X`. -/
  isOpenCover : IsOpenCover fun d : {d : ℤ // 0 < d} ↦ opens d.1
  /-- The open `U_d` is contained in `U_e` if `d` divides `e`. -/
  monotone : ∀ d e : ℤ, 0 < d → 0 < e → d ∣ e → opens d ≤ opens e
  /-- The bijection of `F_d(W)` with the morphisms `W ⟶ U_d`, for `W` quasi-compact. -/
  equiv : ∀ (d : ℤ), 0 < d → ∀ W : Scheme.{u}, CompactSpace W →
    Fd A d W ≃ (W ⟶ (opens d).toScheme)
  /-- The bijections are natural in `W`. -/
  equiv_pullback : ∀ (d : ℤ) (hd : 0 < d) (W W' : Scheme.{u}) (hW : CompactSpace W)
    (hW' : CompactSpace W') (h : W' ⟶ W) (ξ : Fd A d W),
    equiv d hd W' hW' (Fd.pullback h ξ) = h ≫ equiv d hd W hW ξ
  /-- The transition `F_d(W) → F_{a d}(W)` corresponds to the inclusion of `U_d` in `U_{a d}`. -/
  equiv_scale : ∀ (d a : ℤ) (hd : 0 < d) (ha : 0 < a) (W : Scheme.{u}) (hW : CompactSpace W)
    (ξ : Fd A d W),
    equiv (a * d) (mul_pos ha hd) W hW (Fd.scale ha ξ)
      = equiv d hd W hW ξ
        ≫ X.homOfLE (monotone d (a * d) hd (mul_pos ha hd) ⟨a, mul_comm a d⟩)

namespace DegreeRepresentation

variable (R : DegreeRepresentation A X)

/-- The opens `U_d` form a directed family. -/
theorem directed : Directed (· ≤ ·) fun d : {d : ℤ // 0 < d} ↦ R.opens d.1 :=
  fun d d' ↦ ⟨⟨d.1 * d'.1, mul_pos d.2 d'.2⟩,
    R.monotone d.1 _ d.2 (mul_pos d.2 d'.2) ⟨d'.1, rfl⟩,
    R.monotone d'.1 _ d'.2 (mul_pos d.2 d'.2) ⟨d.1, mul_comm d.1 d'.1⟩⟩

/-- The morphism `W ⟶ X` of a class in `F_d(W)`. -/
def classifyDeg (d : ℤ) (hd : 0 < d) {W : Scheme.{u}} (hW : CompactSpace W) (ξ : Fd A d W) :
    W ⟶ X :=
  R.equiv d hd W hW ξ ≫ (R.opens d).ι

/-- The morphism of a class in `F_d(W)` is the corresponding morphism `W ⟶ U_d` followed by the
inclusion. -/
theorem classifyDeg_def (d : ℤ) (hd : 0 < d) {W : Scheme.{u}} (hW : CompactSpace W)
    (ξ : Fd A d W) : R.classifyDeg d hd hW ξ = R.equiv d hd W hW ξ ≫ (R.opens d).ι := rfl

/-- Two classes in `F_d(W)` with the same morphism are equal. -/
theorem classifyDeg_inj {d : ℤ} (hd : 0 < d) {W : Scheme.{u}} (hW : CompactSpace W)
    {ξ η : Fd A d W} (h : R.classifyDeg d hd hW ξ = R.classifyDeg d hd hW η) : ξ = η :=
  (R.equiv d hd W hW).injective ((cancel_mono (f := (R.opens d).ι)).mp h)

/-- The morphism of a class in `F_d(W)` is natural in `W`. -/
theorem classifyDeg_pullback (d : ℤ) (hd : 0 < d) {W W' : Scheme.{u}} (hW : CompactSpace W)
    (hW' : CompactSpace W') (h : W' ⟶ W) (ξ : Fd A d W) :
    R.classifyDeg d hd hW' (Fd.pullback h ξ) = h ≫ R.classifyDeg d hd hW ξ := by
  rw [classifyDeg_def, classifyDeg_def, R.equiv_pullback d hd W W' hW hW' h ξ, Category.assoc]

/-- The transition of a class has the same morphism. -/
theorem classifyDeg_scale (d a : ℤ) (hd : 0 < d) (ha : 0 < a) {W : Scheme.{u}}
    (hW : CompactSpace W) (ξ : Fd A d W) :
    R.classifyDeg (a * d) (mul_pos ha hd) hW (Fd.scale ha ξ) = R.classifyDeg d hd hW ξ := by
  rw [classifyDeg_def, classifyDeg_def, R.equiv_scale d a hd ha W hW ξ, Category.assoc,
    Scheme.homOfLE_ι]

/-- A class in `F_d(W)`, read in a degree equal to `d`, has the same morphism. -/
theorem classifyDeg_congrDegree {d e : ℤ} (hd : 0 < d) (he : 0 < e) (h : d = e)
    {W : Scheme.{u}} (hW : CompactSpace W) (ξ : Fd A d W) :
    R.classifyDeg e he hW (Fd.congrDegree h ξ) = R.classifyDeg d hd hW ξ := by
  subst h
  rw [Fd.congrDegree_self]

/-- The morphism `W ⟶ X` of an element of `F(W)`, for `W` quasi-compact. -/
def classify {W : Scheme.{u}} (hW : CompactSpace W) (ξ : F A W) : W ⟶ X :=
  Quot.lift (fun x : PositiveQuadruple ξ.1 A ↦ R.classifyDeg x.1.1 x.1.2 hW (Fd.mk ξ.1 x.2))
    (fun x y hrel ↦ by
      cases hrel with
      | @strict d P Q h => exact congrArg _ ((Fd.mk_eq_mk_iff P Q).mpr h)
      | @equivalent d d' P Q h =>
          calc R.classifyDeg d.1 d.2 hW (Fd.mk ξ.1 P)
              = R.classifyDeg (d'.1 * d.1) (mul_pos d'.2 d.2) hW
                  (Fd.scale d'.2 (Fd.mk ξ.1 P)) :=
                (R.classifyDeg_scale d.1 d'.1 d.2 d'.2 hW _).symm
            _ = R.classifyDeg (d'.1 * d.1) (mul_pos d'.2 d.2) hW
                  (Fd.congrDegree (mul_comm d.1 d'.1) (Fd.scale d.2 (Fd.mk ξ.1 Q))) :=
                congrArg _ (Fd.scale_eq_of_equivalent d.2 d'.2 h)
            _ = R.classifyDeg (d.1 * d'.1) (mul_pos d.2 d'.2) hW
                  (Fd.scale d.2 (Fd.mk ξ.1 Q)) :=
                R.classifyDeg_congrDegree (mul_pos d.2 d'.2) (mul_pos d'.2 d.2)
                  (mul_comm d.1 d'.1) hW _
            _ = R.classifyDeg d'.1 d'.2 hW (Fd.mk ξ.1 Q) :=
                R.classifyDeg_scale d'.1 d.1 d'.2 d.2 hW _)
    ξ.2

/-- The morphism of the class in `F(W)` of a quadruple is that of its class in `F_d(W)`. -/
@[simp] theorem classify_mk {W : Scheme.{u}} (hW : CompactSpace W) {f : W ⟶ S} {d : ℤ}
    (hd : 0 < d) (P : Quadruple f A d) :
    R.classify hW (F.mk f hd P) = R.classifyDeg d hd hW (Fd.mk f P) := rfl

/-- The map `F_d(W) → F(W)` preserves the morphisms. -/
@[simp] theorem classify_toF {W : Scheme.{u}} (hW : CompactSpace W) {d : ℤ} (hd : 0 < d)
    (ξ : Fd A d W) : R.classify hW (Fd.toF hd ξ) = R.classifyDeg d hd hW ξ := by
  obtain ⟨f, q⟩ := ξ
  induction q using Quotient.ind with
  | _ P => rfl

/-- Two classes in `F_d(W)` and `F_{d'}(W)` with the same morphism have the same image in `F(W)`. -/
theorem classifyDeg_injective {d d' : ℤ} (hd : 0 < d) (hd' : 0 < d') {W : Scheme.{u}}
    (hW : CompactSpace W) (ξ : Fd A d W) (η : Fd A d' W)
    (h : R.classifyDeg d hd hW ξ = R.classifyDeg d' hd' hW η) :
    Fd.toF hd ξ = Fd.toF hd' η := by
  have hcongr : Fd.congrDegree (mul_comm d' d) (Fd.scale hd' ξ) = Fd.scale hd η := by
    refine R.classifyDeg_inj (mul_pos hd hd') hW ?_
    rwa [R.classifyDeg_congrDegree (mul_pos hd' hd) (mul_pos hd hd') (mul_comm d' d) hW,
      R.classifyDeg_scale d d' hd hd' hW, R.classifyDeg_scale d' d hd' hd hW]
  calc Fd.toF hd ξ = Fd.toF (mul_pos hd' hd) (Fd.scale hd' ξ) := (Fd.toF_scale hd hd' ξ).symm
    _ = Fd.toF (mul_pos hd hd') (Fd.congrDegree (mul_comm d' d) (Fd.scale hd' ξ)) :=
        (Fd.toF_congrDegree (mul_pos hd' hd) (mul_pos hd hd') (mul_comm d' d) _).symm
    _ = Fd.toF (mul_pos hd hd') (Fd.scale hd η) := congrArg _ hcongr
    _ = Fd.toF hd' η := Fd.toF_scale hd' hd η

/-- An element of `F(W)` is determined by its morphism. -/
theorem classify_injective {W : Scheme.{u}} (hW : CompactSpace W) :
    Function.Injective (R.classify hW) := by
  rintro ⟨f, ⟨⟨d, hd⟩, P⟩⟩ ⟨f', ⟨⟨d', hd'⟩, Q⟩⟩ h
  exact R.classifyDeg_injective hd hd' hW (Fd.mk f P) (Fd.mk f' Q) h

/-- Every morphism `W ⟶ X` is that of an element of `F(W)`. -/
theorem classify_surjective {W : Scheme.{u}} (hW : CompactSpace W) :
    Function.Surjective (R.classify hW) := by
  intro φ
  have := hW
  obtain ⟨d, ψ, hψ⟩ :=
    Scheme.exists_factorization_of_directed R.isOpenCover R.directed φ
  refine ⟨Fd.toF d.2 ((R.equiv d.1 d.2 W hW).symm ψ), ?_⟩
  rwa [R.classify_toF hW d.2, classifyDeg_def, Equiv.apply_symm_apply]

/-- The bijections of `F(W)` with the morphisms `W ⟶ X`, natural in the quasi-compact scheme `W`. -/
def qcClassifying : Scheme.QcClassifying (F.functor A) X where
  hom _ hW ξ := R.classify hW ξ
  hom_map W W' hW hW' h x := by
    change R.classify hW' (F.pullback h x) = h ≫ R.classify hW x
    obtain ⟨f, q⟩ := x
    induction q using Quot.ind with
    | _ y =>
      obtain ⟨⟨d, hd⟩, P⟩ := y
      change R.classify hW' (F.pullback h (F.mk f hd P)) = h ≫ R.classify hW (F.mk f hd P)
      rw [F.pullback_mk, R.classify_mk, R.classify_mk, ← Fd.pullback_mk,
        R.classifyDeg_pullback d hd hW hW' h]
  bijective _ hW := ⟨R.classify_injective hW, R.classify_surjective hW⟩

end DegreeRepresentation

/-- If the opens `U_d` of a cover of `X` represent the functors `F_d`, compatibly with the
transitions, then `X` represents the functor `F`. -/
def F.representableBy (R : DegreeRepresentation A X) : (F.limFunctor A).RepresentableBy X :=
  Scheme.QcClassifying.representableBy R.qcClassifying

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
