/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/PicardFunctorRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.Basic
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.PicardOfCurve
import Preliminaries.SetTheory.Cutoff
import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.BaseChange
import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.Exact
import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.Surjective
import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.CurveBridges

/-!
# The Picard functor of a smooth projective curve is representable

Let $k$ be a separably closed field and $X$ a smooth projective curve over $k$ with a rational point
$\sigma$. Every element of $\operatorname{Pic}_{X/k}(T)$ is the class of an invertible module on
$X_T$, which is unique up to a twist by an invertible module on $T$, and so there is exactly one
rigidified class that maps to it. Hence a group scheme that represents the rigidified functor
$\operatorname{Pic}_{X/k,\sigma}$ represents $\operatorname{Pic}_{X/k}$ on the big fppf site.

## Main definitions

* `DCAG.RigidifiedPicard.toSite`: the map from rigidified classes to the Picard functor.
* `DCAG.RigidifiedPicard.picardFunctorRepresentableBy`: the group scheme represents
  $\operatorname{Pic}_{X/k}$.

## Main results

* `DCAG.RigidifiedPicard.isRepresentable_picardFunctor_of_isSepClosed`: $\operatorname{Pic}_{X/k}$
  is representable.

## References

* [Stacks Project, Tag 0B9Z](https://stacks.math.columbia.edu/tag/0B9Z)
* [Stacks Project, Tag 0B9N](https://stacks.math.columbia.edu/tag/0B9N)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.RigidifiedPicard

variable (B : BigFppfSite.{u}) {k : Type u} [Field k] {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)

/-- An object of the site over $k$ as a scheme over $k$. It is an abbreviation, so that the results
on `Over.mk` apply. -/
abbrev siteOver (T : BigFppfOver B (Spec (.of k)) hk) : Over (Spec (.of k)) :=
  Over.mk (B.inclusion.map T.hom)

/-- A morphism of the site over $k$ as a morphism of schemes over $k$. It is an abbreviation, so
that the results on `Over.homMk` apply. -/
abbrev siteHom {T U : BigFppfOver B (Spec (.of k)) hk} (g : T ⟶ U) :
    siteOver B hk T ⟶ siteOver B hk U :=
  Over.homMk (B.inclusion.map g.left)
    ((B.inclusion.map_comp _ _).symm.trans (congrArg B.inclusion.map (Over.w g)))

/-! ### Rigidified classes and the Picard functor -/

section Class

variable (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 _)

/-- The element of $\operatorname{Pic}_{X/k}(T)$ of an element of
$\operatorname{Pic}_{X/k,\sigma}(T)$. -/
def toSite (T : BigFppfOver B (Spec (.of k)) hk)
    (x : (functor (B.inclusion.map f) σ hσ ⋙ forget GrpCat).obj (op (siteOver B hk T))) :
    (DCAG.PicardFunctor.picardFunctor B hX hk f).obj (op T) :=
  DCAG.PicardFunctor.toPicardFunctorHom B hX hk f T (classOfElt (B.inclusion.map f) σ hσ x)

/-- The map `toSite` is natural in $T$. -/
theorem toSite_naturality {T U : BigFppfOver B (Spec (.of k)) hk} (g : T ⟶ U)
    (x : (functor (B.inclusion.map f) σ hσ ⋙ forget GrpCat).obj (op (siteOver B hk U))) :
    toSite B hX hk f σ hσ T
        ((functor (B.inclusion.map f) σ hσ ⋙ forget GrpCat).map (siteHom B hk g).op x) =
      (DCAG.PicardFunctor.picardFunctor B hX hk f).map g.op (toSite B hX hk f σ hσ U x) :=
  (congrArg (DCAG.PicardFunctor.toPicardFunctorHom B hX hk f T)
    (functor_map_val (B.inclusion.map f) σ hσ (siteHom B hk g) x)).trans
    (DCAG.PicardFunctor.toPicardFunctor_app_naturality B hX hk f g _)

/-- If $\mathcal{O}_U \to f_{U,*}\mathcal{O}_{X_U}$ is an isomorphism for every $U$, then `toSite`
is a bijection from $\operatorname{Pic}_{X/k,\sigma}(T)$ to $\operatorname{Pic}_{X/k}(T)$. -/
theorem toSite_bijective
    (hOiso : ∀ U : BigFppfOver B (Spec (.of k)) hk,
      IsIso (DCAG.PicardFunctor.baseChangeProj B hX hk f U).toLRSHom.toHom.c)
    (T : BigFppfOver B (Spec (.of k)) hk) :
    Function.Bijective (toSite B hX hk f σ hσ T) := by
  refine ⟨fun x y hxy ↦ ext_functor (B.inclusion.map f) σ hσ
    (DCAG.PicardFunctor.eq_of_schemePullbackClass_baseChangeSection_eq_zero B hX hk f σ hσ hOiso T
      _ _ (schemePullbackClass_bcSection_classOfElt (B.inclusion.map f) σ hσ x)
      (schemePullbackClass_bcSection_classOfElt (B.inclusion.map f) σ hσ y) hxy), fun z ↦ ?_⟩
  obtain ⟨c, rfl⟩ := DCAG.PicardFunctor.surjective_toPicardFunctorHom B hX hk f σ hσ hOiso T z
  refine ⟨mkElt (B.inclusion.map f) σ hσ (normalize (B.inclusion.map f) σ hσ (siteOver B hk T) c)
    (schemePullbackClass_bcSection_normalize (B.inclusion.map f) σ hσ (siteOver B hk T) c), ?_⟩
  rw [toSite, classOfElt_mkElt, normalize, map_sub]
  exact (congrArg (_ - ·)
    (DCAG.PicardFunctor.toPicardFunctorHom_schemePullbackClass_baseChangeProj B hX hk f T _)).trans
    (sub_zero _)

end Class

/-! ### A group scheme that represents the Picard functor -/

section Representable

variable (P : Grp (Over (Spec (.of k)))) (hP : B.Contains P.X.left)

/-- The object of the site of a group scheme over $k$ whose underlying scheme lies in the site. It
is an abbreviation, so that the results on `Over.mk` apply. -/
abbrev siteObj : BigFppfOver B (Spec (.of k)) hk :=
  Over.mk (B.inclusion.preimage P.X.hom : B.obj hP ⟶ B.obj hk)

/-- The morphisms of the site from $T$ to $P$ are the morphisms of schemes over $k$ from $T$ to
$P$. -/
def siteHomEquiv (T : BigFppfOver B (Spec (.of k)) hk) :
    (T ⟶ siteObj B hk P hP) ≃ (siteOver B hk T ⟶ P.X) where
  toFun a := Over.homMk (B.inclusion.map a.left) (by
    refine Eq.trans ?_ ((B.inclusion.map_comp _ _).symm.trans (congrArg B.inclusion.map (Over.w a)))
    exact congrArg (B.inclusion.map a.left ≫ ·)
      (B.inclusion.map_preimage (X := B.obj hP) (Y := B.obj hk) P.X.hom).symm)
  invFun b := Over.homMk (B.inclusion.preimage (X := T.left) (Y := B.obj hP) b.left) (by
    refine B.inclusion.map_injective ((B.inclusion.map_comp _ _).trans (Eq.trans ?_ (Over.w b)))
    exact congrArg₂ (· ≫ ·) (B.inclusion.map_preimage (X := T.left) (Y := B.obj hP) b.left)
      (B.inclusion.map_preimage (X := B.obj hP) (Y := B.obj hk) P.X.hom))
  left_inv a := Over.OverMorphism.ext (B.inclusion.preimage_map a.left)
  right_inv b := Over.OverMorphism.ext
    (B.inclusion.map_preimage (X := T.left) (Y := B.obj hP) b.left)

/-- The bijection `siteHomEquiv` is compatible with the composition with a morphism $T \to U$ of the
site. -/
theorem siteHomEquiv_comp {T U : BigFppfOver B (Spec (.of k)) hk} (g : T ⟶ U)
    (a : U ⟶ siteObj B hk P hP) :
    siteHomEquiv B hk P hP T (g ≫ a) = siteHom B hk g ≫ siteHomEquiv B hk P hP U a :=
  Over.OverMorphism.ext (B.inclusion.map_comp g.left a.left)

variable (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 _)
  (e : yonedaGrp.obj P ≅ functor (B.inclusion.map f) σ hσ)

/-- Let $P$ be a group scheme that represents the functor $\operatorname{Pic}_{X/k,\sigma}$. If
$\mathcal{O}_T \to f_{T,*}\mathcal{O}_{X_T}$ is an isomorphism for every $T$, then $P$ represents
$\operatorname{Pic}_{X/k}$. -/
def picardFunctorRepresentableBy
    (hOiso : ∀ U : BigFppfOver B (Spec (.of k)) hk,
      IsIso (DCAG.PicardFunctor.baseChangeProj B hX hk f U).toLRSHom.toHom.c) :
    (DCAG.PicardFunctor.picardFunctor B hX hk f).RepresentableBy (siteObj B hk P hP) where
  homEquiv {T} := (siteHomEquiv B hk P hP T).trans <|
    Equiv.trans ⟨homElt (B.inclusion.map f) σ hσ P e, eltHom (B.inclusion.map f) σ hσ P e,
      eltHom_homElt (B.inclusion.map f) σ hσ P e, homElt_eltHom (B.inclusion.map f) σ hσ P e⟩
    (Equiv.ofBijective _ (toSite_bijective B hX hk f σ hσ hOiso T))
  homEquiv_comp {T U} g a := by
    refine Eq.trans ?_ (toSite_naturality B hX hk f σ hσ g _)
    refine congrArg (toSite B hX hk f σ hσ T) ?_
    exact (congrArg _ (siteHomEquiv_comp B hk P hP g a)).trans
      (homElt_comp (B.inclusion.map f) σ hσ P e _ _)

end Representable

/-- Let $P$ represent the rigidified Picard functor of a curve over $k$. If its degree components
are quasi-compact and locally of finite type over $k$, then $P$ lies in the site, as the union of
countably many opens whose size is at most that of $\operatorname{Spec} k$. -/
theorem contains_of_degreeLocus {k : Type u} [Field k] {X : Scheme.{u}} (F : X ⟶ Spec (.of k))
    [Flat F] [LocallyOfFinitePresentation F] [IsProper F]
    (hdim : ∀ s, topologicalKrullDim ↥(F.fiber s) ≤ 1) (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ F = 𝟙 _)
    (P : Grp (Over (Spec (.of k)))) (e : yonedaGrp.obj P ≅ functor F σ hσ)
    (hk : B.Contains (Spec (.of k)))
    (hqc : ∀ d, QuasiCompact ((degreeLocus F hdim σ hσ P e d).ι ≫ P.X.hom))
    (hlft : ∀ d, LocallyOfFiniteType ((degreeLocus F hdim σ hσ P e d).ι ≫ P.X.hom)) :
    B.Contains P.X.left := by
  refine B.contains_of_openCover_of_size_le (ι := ULift.{u} ℤ)
    (max_lt B.aleph0_lt_cutoff hk) ?_
    (fun d ↦ (degreeLocus F hdim σ hσ P e d.down).ι) (fun y ↦ ?_) (fun d ↦ ?_)
  · rw [Cardinal.mk_uLift, Cardinal.mk_int, Cardinal.lift_aleph0]
    exact le_max_left _ _
  · refine ⟨⟨degreeFunction F hdim σ hσ P e y⟩, ?_⟩
    rw [Scheme.Opens.range_ι]
    exact rfl
  · have := hqc d.down
    have := hlft d.down
    exact (Scheme.size_le_of_locallyOfFiniteType_of_quasiCompact
      ((degreeLocus F hdim σ hσ P e d.down).ι ≫ P.X.hom)).trans (le_max_right _ _)

/-- The Picard functor $\operatorname{Pic}_{X/k}$ of a smooth projective curve $X$ over a separably
closed field $k$ is representable. -/
@[stacks 0B9Z]
theorem isRepresentable_picardFunctor_of_isSepClosed (k : Type u) [Field k] [IsSepClosed k]
    (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X) (hk : B.Contains (Spec (.of k)))
    (f : B.obj hX ⟶ B.obj hk) [IsCurve k (B.inclusion.map f)] [Smooth (B.inclusion.map f)]
    (hproj : IsProjectiveMorphism (B.inclusion.map f)) :
    (DCAG.PicardFunctor.picardFunctor B hX hk f).IsRepresentable := by
  have : IsProper (B.inclusion.map f) := isProper_of_isProjectiveMorphism _ hproj
  have : IsIntegral X := inferInstanceAs (IsIntegral (B.inclusion.obj (B.obj hX)))
  obtain ⟨σ, hσ, P, e, -, -, h, -⟩ := exists_picardScheme k (B.inclusion.map f) hproj
  have hP : B.Contains P.X.left := contains_of_degreeLocus B (B.inclusion.map f) _ σ hσ P e hk
    (fun d ↦ (h d).2.1.toQuasiCompact) fun d ↦ (h d).2.1.toLocallyOfFiniteType
  exact (picardFunctorRepresentableBy B hX hk f P hP σ hσ e
    fun U ↦ isIso_bcProj_c (B.inclusion.map f) σ hσ (siteOver B hk U)).isRepresentable

end DCAG.RigidifiedPicard

end
