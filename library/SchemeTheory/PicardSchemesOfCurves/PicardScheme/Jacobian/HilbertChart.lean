/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/HilbertChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.FamilyDegree
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.CohomologyOpenSubfunctor
import SchemeTheory.ConstructionsOfSchemes.PicardScheme.Jacobian.PicardSpecField

/-!
# The normalized Abel class of a Hilbert family and the chart of the Hilbert scheme

Let $f : X \to S$ be a proper smooth relative curve with a section $\sigma$, let $\theta$ be a
Picard class of $X$, and let $H$ represent the Hilbert functor of degree $g$. A relative effective
divisor $D$ of $X_T$ has the Abel class $[\mathcal{O}(D)]$; the class
$[\mathcal{O}(D)] - \operatorname{pr}_X^*\theta$ becomes a rigidified class after the subtraction of
a class of the base. The divisors for which $Rf_{T,*}\mathcal{O}(D)$ is invertible in degree zero
are the points of an open $W \subseteq H$.

## Main definitions

* `DCAG.RigidifiedPicard.HasInvertibleDirectImage`: the direct image of a class is an invertible
  module in degree zero.
* `DCAG.RigidifiedPicard.normalize`: the rigidified class $c - \pi^*\sigma_T^*c$.
* `DCAG.RigidifiedPicard.abelNormalized`: the normalization of
  $[\mathcal{O}(D)] - \operatorname{pr}_X^*\theta$.

## Main results

* `DCAG.RigidifiedPicard.hasInvertibleDirectImage_add_bcProj_iff`: the condition does not change
  under a twist by a class of the base.
* `DCAG.RigidifiedPicard.exists_chartOpen`: the open $W \subseteq H$.

## References

* [Stacks Project, Tag 0B9X](https://stacks.math.columbia.edu/tag/0B9X)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

universe u

namespace DCAG.Picard

variable {Y Z : Scheme.{u}} (g : Y ⟶ Z)

/-- The pullback of the zero class is zero. -/
theorem schemePullbackClass_zero : schemePullbackClass g (0 : ofScheme Z) = 0 :=
  map_zero (schemePullbackClassHom g)

/-- The pullback of the negative of a class is the negative of the pullback. -/
theorem schemePullbackClass_neg (a : ofScheme Z) :
    schemePullbackClass g (-a) = -schemePullbackClass g a :=
  map_neg (schemePullbackClassHom g) a

/-- The pullback of a difference of classes is the difference of the pullbacks. -/
theorem schemePullbackClass_sub (a b : ofScheme Z) :
    schemePullbackClass g (a - b) = schemePullbackClass g a - schemePullbackClass g b :=
  map_sub (schemePullbackClassHom g) a b

end DCAG.Picard

namespace DCAG.Hilbert

/-- A morphism over `S` factors through an open of its target if and only if its range lies in the
open. -/
theorem Over.exists_comp_restrictι_eq_iff {S : Scheme.{u}} {T H : Over S} (W : H.left.Opens)
    (m : T ⟶ H) :
    (∃ a : T ⟶ Over.restrict H W, a ≫ Over.restrictι H W = m) ↔
      Set.range m.left ⊆ (W : Set H.left) := by
  refine ⟨?_, fun h ↦ ⟨Over.homMk (IsOpenImmersion.lift W.ι m.left (by simpa using h)) ?_,
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩⟩
  · rintro ⟨a, rfl⟩ _ ⟨x, rfl⟩
    exact (a.left x).2
  · exact (IsOpenImmersion.lift_fac_assoc _ _ _ _).trans (Over.w m)

/-- The inclusion of an open of a scheme over `S` is a monomorphism over `S`. -/
instance {S : Scheme.{u}} (H : Over S) (W : H.left.Opens) : Mono (Over.restrictι H W) :=
  have : Mono (Over.restrictι H W).left := inferInstanceAs (Mono W.ι)
  Over.mono_of_mono_left _

end DCAG.Hilbert

namespace DCAG.RigidifiedPicard

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-! ### Invertible direct image -/

/-- The condition that $Rf_{T,*}$ of (the module chosen in) a class of $X_T$ is an invertible module
placed in degree zero. -/
def HasInvertibleDirectImage (T : Over S) (c : DCAG.Picard.ofScheme (bc f T)) : Prop :=
  HasDerivedPushforwardRank (bcProj f T) (DCAG.Picard.picardRepresentative _ c).obj 0 1

/-- A class $c$ satisfies `IsCohomologyClass` for $\theta$ if and only if the direct image of
$c + \operatorname{pr}_X^*\theta$ is invertible in degree zero. -/
theorem isCohomologyClass_iff (θ : DCAG.Picard.ofScheme X) (T : Over S)
    (c : DCAG.Picard.ofScheme (bc f T)) :
    IsCohomologyClass f θ T c ↔
      HasInvertibleDirectImage f T
        (c + DCAG.Picard.schemePullbackClass (pullback.fst f T.hom) θ) :=
  Iff.rfl

/-- For $\theta = 0$ a class satisfies `IsCohomologyClass` if and only if its direct image is
invertible in degree zero. -/
theorem isCohomologyClass_zero_iff (T : Over S) (c : DCAG.Picard.ofScheme (bc f T)) :
    IsCohomologyClass f 0 T c ↔ HasInvertibleDirectImage f T c := by
  rw [isCohomologyClass_iff, DCAG.Picard.schemePullbackClass_zero, add_zero]

section Twist

variable [Flat f] [LocallyOfFinitePresentation f] [IsProper f]

/-- If the direct image of $c$ is invertible in degree zero, then so is that of $c$ plus a class
pulled back from the base. -/
theorem hasInvertibleDirectImage_add_bcProj (T : Over S) (c : DCAG.Picard.ofScheme (bc f T))
    (n : DCAG.Picard.ofScheme T.left) (hc : HasInvertibleDirectImage f T c) :
    HasInvertibleDirectImage f T (c + DCAG.Picard.schemePullbackClass (bcProj f T) n) := by
  rw [← isCohomologyClass_zero_iff] at hc ⊢
  obtain ⟨U, hU⟩ := exists_opens_isCohomologyClass_iff f 0 T
    (c + DCAG.Picard.schemePullbackClass (bcProj f T) n)
  have h := hU T (𝟙 T)
  rw [bcMap_id, DCAG.Picard.schemePullbackClass_id] at h
  refine h.2 ?_
  rintro _ ⟨t, rfl⟩
  obtain ⟨V, htV, hV⟩ := DCAG.Picard.exists_mem_schemePullbackClass_eq_zero n t
  refine (hU _ (DCAG.Hilbert.Over.restrictι T V)).1 ?_ ⟨⟨t, htV⟩, rfl⟩
  rw [DCAG.Picard.schemePullbackClass_add, schemePullbackClass_bcProj_natural,
    show DCAG.Picard.schemePullbackClass (DCAG.Hilbert.Over.restrictι T V).left n = 0 from hV,
    DCAG.Picard.schemePullbackClass_zero, add_zero]
  exact hc.schemePullbackClass_bcMap _

/-- The direct image of $c$ plus a class pulled back from the base is invertible in degree zero if
and only if that of $c$ is. -/
theorem hasInvertibleDirectImage_add_bcProj_iff (T : Over S) (c : DCAG.Picard.ofScheme (bc f T))
    (n : DCAG.Picard.ofScheme T.left) :
    HasInvertibleDirectImage f T (c + DCAG.Picard.schemePullbackClass (bcProj f T) n) ↔
      HasInvertibleDirectImage f T c := by
  refine ⟨fun h ↦ ?_, hasInvertibleDirectImage_add_bcProj f T c n⟩
  have h' := hasInvertibleDirectImage_add_bcProj f T _ (-n) h
  rwa [DCAG.Picard.schemePullbackClass_neg, add_neg_cancel_right] at h'

end Twist

/-! ### Normalization along the section -/

section Normalize

variable (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S)

/-- The normalization $c - \pi^*\sigma_T^*c$ of a class $c$ of $X_T$ along the section. -/
def normalize (T : Over S) (c : DCAG.Picard.ofScheme (bc f T)) :
    DCAG.Picard.ofScheme (bc f T) :=
  c - DCAG.Picard.schemePullbackClass (bcProj f T)
    (DCAG.Picard.schemePullbackClass (bcSection f σ hσ T) c)

/-- The normalization of a class is killed by the pullback along the section. -/
theorem schemePullbackClass_bcSection_normalize (T : Over S) (c : DCAG.Picard.ofScheme (bc f T)) :
    DCAG.Picard.schemePullbackClass (bcSection f σ hσ T) (normalize f σ hσ T c) = 0 := by
  rw [normalize, DCAG.Picard.schemePullbackClass_sub, schemePullbackClass_bcSection_bcProj,
    sub_self]

/-- The normalization does not change under the addition of a class pulled back from the base. -/
theorem normalize_add_bcProj (T : Over S) (c : DCAG.Picard.ofScheme (bc f T))
    (n : DCAG.Picard.ofScheme T.left) :
    normalize f σ hσ T (c + DCAG.Picard.schemePullbackClass (bcProj f T) n) =
      normalize f σ hσ T c := by
  rw [normalize, normalize, DCAG.Picard.schemePullbackClass_add,
    DCAG.Picard.schemePullbackClass_add, schemePullbackClass_bcSection_bcProj,
    add_sub_add_right_eq_sub]

/-- A class killed by the pullback along the section is its own normalization. -/
theorem normalize_eq_self (T : Over S) (c : DCAG.Picard.ofScheme (bc f T))
    (hc : DCAG.Picard.schemePullbackClass (bcSection f σ hσ T) c = 0) :
    normalize f σ hσ T c = c := by
  rw [normalize, hc, DCAG.Picard.schemePullbackClass_zero, sub_zero]

/-- The normalization commutes with the pullback along $X_{T'} \to X_T$. -/
theorem normalize_bcMap {T T' : Over S} (g : T' ⟶ T) (c : DCAG.Picard.ofScheme (bc f T)) :
    DCAG.Picard.schemePullbackClass (bcMap f g) (normalize f σ hσ T c) =
      normalize f σ hσ T' (DCAG.Picard.schemePullbackClass (bcMap f g) c) := by
  rw [normalize, normalize, DCAG.Picard.schemePullbackClass_sub,
    schemePullbackClass_bcProj_natural, schemePullbackClass_bcSection_natural]

variable [IsProper f] (hdim : ∀ s : S, topologicalKrullDim ↥(f.fiber s) ≤ 1)

/-- A class pulled back from the base has degree zero on every fibre. -/
theorem relativeInvertibleDegreeHomAt_bcProj (T : Over S) (t : T.left)
    (n : DCAG.Picard.ofScheme T.left) :
    relativeInvertibleDegreeHomAt (bcProj f T) (topologicalKrullDim_fiber_bcProj_le f hdim T) t
      (DCAG.Picard.schemePullbackClass (bcProj f T) n) = 0 := by
  rw [relativeInvertibleDegreeHomAt_apply, DCAG.Picard.schemePullbackClass_comp,
    Scheme.Hom.fiber_fac, ← DCAG.Picard.schemePullbackClass_comp,
    DCAG.Picard.eq_zero_of_isField _ (DCAG.Picard.schemePullbackClass _ n),
    DCAG.Picard.schemePullbackClass_zero, map_zero]

/-- The normalization does not change the degree on a fibre. -/
theorem relativeInvertibleDegreeHomAt_normalize (T : Over S) (c : DCAG.Picard.ofScheme (bc f T))
    (t : T.left) :
    relativeInvertibleDegreeHomAt (bcProj f T) (topologicalKrullDim_fiber_bcProj_le f hdim T) t
        (normalize f σ hσ T c) =
      relativeInvertibleDegreeHomAt (bcProj f T) (topologicalKrullDim_fiber_bcProj_le f hdim T) t
        c := by
  rw [normalize, map_sub, relativeInvertibleDegreeHomAt_bcProj f hdim, sub_zero]

/-- The degree of $\operatorname{pr}_X^*\theta$ on the fibre over $t$ is the degree of $\theta$ on
the fibre over the image of $t$. -/
theorem relativeInvertibleDegreeHomAt_fst (θ : DCAG.Picard.ofScheme X) (T : Over S) (t : T.left) :
    relativeInvertibleDegreeHomAt (bcProj f T) (topologicalKrullDim_fiber_bcProj_le f hdim T) t
      (DCAG.Picard.schemePullbackClass (pullback.fst f T.hom) θ) =
      relativeInvertibleDegreeHomAt f hdim (T.hom t) θ :=
  relativeInvertibleDegreeHomAt_schemePullbackClass_of_isPullback
    (IsPullback.of_hasPullback f T.hom) hdim _ t θ

end Normalize

/-! ### The Abel class of a Hilbert family -/

section Abel

variable [SmoothOfRelativeDimension 1 f]

/-- The class $[\mathcal{O}(D)]$ of a Hilbert family $D$ over $T$ in the Picard group of $X_T$. It
is an abbreviation, so that the results on `HilbertFamily.picardClass` apply. -/
abbrev abelClass {d : ℕ} {T : Over S} (Z : DCAG.Hilbert.HilbertFamily (Over.mk f) T d) :
    DCAG.Picard.ofScheme (bc f T) :=
  DCAG.Hilbert.HilbertFamily.picardClass Z

/-- The Abel class of the base change of a Hilbert family is the pullback of its Abel class. -/
theorem abelClass_baseChange {d : ℕ} {T T' : Over S} (g : T' ⟶ T)
    (Z : DCAG.Hilbert.HilbertFamily (Over.mk f) T d) :
    DCAG.Picard.schemePullbackClass (bcMap f g) (abelClass f Z) =
      abelClass f (DCAG.Hilbert.baseChange (Over.mk f) g Z) :=
  DCAG.Hilbert.HilbertFamily.picardClass_baseChange g Z

/-- The Abel class of a Hilbert family of degree $d$ has degree $d$ on every fibre. -/
theorem relativeInvertibleDegreeHomAt_abelClass [IsProper f]
    (hdim : ∀ s : S, topologicalKrullDim ↥(f.fiber s) ≤ 1) {d : ℕ} {T : Over S}
    (Z : DCAG.Hilbert.HilbertFamily (Over.mk f) T d) (t : T.left) :
    relativeInvertibleDegreeHomAt (bcProj f T) (topologicalKrullDim_fiber_bcProj_le f hdim T) t
      (abelClass f Z) = d :=
  have : IsProper ((Over.pullback T.hom).obj (Over.mk f)).hom := isProper_bcProj f T
  Z.relativeInvertibleDegreeHomAt_picardClass (topologicalKrullDim_fiber_bcProj_le f hdim T) t

variable (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S) (θ : DCAG.Picard.ofScheme X)

/-- The normalization of $[\mathcal{O}(Z)] - \operatorname{pr}_X^*\theta$ for a Hilbert family $Z$
over $T$. -/
def abelNormalized {d : ℕ} {T : Over S} (Z : DCAG.Hilbert.HilbertFamily (Over.mk f) T d) :
    DCAG.Picard.ofScheme (bc f T) :=
  normalize f σ hσ T (abelClass f Z -
    DCAG.Picard.schemePullbackClass (pullback.fst f T.hom) θ)

/-- For $\theta = 0$ the normalized Abel class is the normalization of the Abel class. -/
theorem abelNormalized_zero {d : ℕ} {T : Over S}
    (Z : DCAG.Hilbert.HilbertFamily (Over.mk f) T d) :
    abelNormalized f σ hσ 0 Z = normalize f σ hσ T (abelClass f Z) := by
  rw [abelNormalized, DCAG.Picard.schemePullbackClass_zero, sub_zero]

/-- The normalized Abel class of the base change of a Hilbert family is the pullback of its
normalized Abel class. -/
theorem abelNormalized_baseChange {d : ℕ} {T T' : Over S}
    (g : T' ⟶ T) (Z : DCAG.Hilbert.HilbertFamily (Over.mk f) T d) :
    DCAG.Picard.schemePullbackClass (bcMap f g) (abelNormalized f σ hσ θ Z) =
      abelNormalized f σ hσ θ (DCAG.Hilbert.baseChange (Over.mk f) g Z) := by
  rw [abelNormalized, abelNormalized, normalize_bcMap, DCAG.Picard.schemePullbackClass_sub,
    abelClass_baseChange, DCAG.Picard.schemePullbackClass_comp, bcMap_fst]

/-- The normalized Abel class plus $\operatorname{pr}_X^*\theta$ is the Abel class plus a class
pulled back from the base. -/
theorem abelNormalized_add_eq {d : ℕ} {T : Over S}
    (Z : DCAG.Hilbert.HilbertFamily (Over.mk f) T d) :
    ∃ n : DCAG.Picard.ofScheme T.left,
      abelNormalized f σ hσ θ Z + DCAG.Picard.schemePullbackClass (pullback.fst f T.hom) θ =
        abelClass f Z + DCAG.Picard.schemePullbackClass (bcProj f T) n := by
  refine ⟨-DCAG.Picard.schemePullbackClass (bcSection f σ hσ T)
    (abelClass f Z - DCAG.Picard.schemePullbackClass (pullback.fst f T.hom) θ), ?_⟩
  rw [abelNormalized, normalize, DCAG.Picard.schemePullbackClass_neg, ← sub_eq_add_neg,
    sub_add_eq_add_sub, sub_add_cancel]

/-! ### The chart -/

variable {g : ℕ} {H : Over S} (hH : DCAG.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk f) H g)

/-- The normalized Abel class of the Hilbert family of a morphism $m : T \to H$. It is an
abbreviation, so that the results on `abelNormalized` apply. -/
abbrev chartClass {T : Over S} (m : T ⟶ H) : DCAG.Picard.ofScheme (bc f T) :=
  abelNormalized f σ hσ θ (hH.family m)

/-- The class of $a ≫ m$ is the pullback along $a$ of the class of $m$. -/
theorem chartClass_comp {T T' : Over S} (a : T' ⟶ T) (m : T ⟶ H) :
    chartClass f σ hσ θ hH (a ≫ m) =
      DCAG.Picard.schemePullbackClass (bcMap f a) (chartClass f σ hσ θ hH m) := by
  have h : hH.family (a ≫ m) = DCAG.Hilbert.baseChange (Over.mk f) a (hH.family m) :=
    DCAG.Hilbert.HilbertFamily.ext (hH.naturality a m)
  rw [chartClass, chartClass, abelNormalized_baseChange, h]

/-- The class of a morphism $m : T \to H$ is killed by the pullback along the section. -/
theorem schemePullbackClass_bcSection_chartClass {T : Over S} (m : T ⟶ H) :
    DCAG.Picard.schemePullbackClass (bcSection f σ hσ T) (chartClass f σ hσ θ hH m) = 0 :=
  schemePullbackClass_bcSection_normalize f σ hσ T _

variable [Flat f] [LocallyOfFinitePresentation f] [IsProper f]

/-- The class of $m : T \to H$ satisfies `IsCohomologyClass` for $\theta$ if and only if the direct
image of the Abel class of the family of $m$ is invertible in degree zero. -/
theorem isCohomologyClass_chartClass_iff {T : Over S} (m : T ⟶ H) :
    IsCohomologyClass f θ T (chartClass f σ hσ θ hH m) ↔
      HasInvertibleDirectImage f T (abelClass f (hH.family m)) := by
  obtain ⟨n, hn⟩ := abelNormalized_add_eq f σ hσ θ (hH.family m)
  rw [isCohomologyClass_iff, chartClass, hn, hasInvertibleDirectImage_add_bcProj_iff]

/-- The morphisms $m : T \to H$ for which the direct image of the Abel class is invertible in degree
zero are those into an open $W \subseteq H$. -/
theorem exists_chartOpen :
    ∃ W : H.left.Opens, ∀ (T : Over S) (m : T ⟶ H),
      HasInvertibleDirectImage f T (abelClass f (hH.family m)) ↔
        Set.range m.left ⊆ (W : Set H.left) := by
  obtain ⟨W, hW⟩ := exists_opens_isCohomologyClass_iff f 0 H (abelClass f (hH.family (𝟙 H)))
  refine ⟨W, fun T m ↦ ?_⟩
  have h : hH.family m = DCAG.Hilbert.baseChange (Over.mk f) m (hH.family (𝟙 H)) :=
    (congrArg hH.family (Category.comp_id m)).symm.trans
      (DCAG.Hilbert.HilbertFamily.ext (hH.naturality m (𝟙 H)))
  rw [← hW, isCohomologyClass_zero_iff, abelClass_baseChange, ← h]

end Abel

end DCAG.RigidifiedPicard

end
