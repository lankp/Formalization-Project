/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/NormalizedRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.DenseOpenAgreement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiGluingInSite
public import SchemeTheory.PicardSchemesOfCurves.AbelMap.Basic
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.CurvePicard.Normalized
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.CurvePicard.NormalizedFamilies
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical

/-!
# The normalized subfunctor of the Picard functor of a curve is representable

Let $X$ be a smooth projective geometrically irreducible curve of genus $g$ over a field $k$ with a
rational point. The normalized subfunctor $F$ of $\operatorname{Pic}_{X/k}$ consists of the elements
with $H^1 = 0$ and $\dim H^0 = 1$ on every fibre. Let $H$ represent the Hilbert functor
$\operatorname{Hilb}^g_{X/k}$, and let $W \subseteq H$ be the open on which the class of
$\mathcal{O}(D)$ for the universal divisor $D$ is normalized. Then $W$ represents $F$: a divisor
$D$ on $X_T$ corresponds to the class of $\mathcal{O}(D)$.

## Main definitions

* `DCAG.PicardFunctor.curveNormalized`: the subfunctor $F$.
* `DCAG.PicardFunctor.curveNormalizedLocus`: the open of $T$ on which an element of
  $\operatorname{Pic}_{X/k}(T)$ is normalized.
* `DCAG.PicardFunctor.normalizedHilbertOpen`: the scheme $W$.
* `DCAG.PicardFunctor.normalizedRepresentableBy`: it represents $F$.

## References

* [Stacks Project, Tag 0B9X](https://stacks.math.columbia.edu/tag/0B9X)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open DCAG.PicardCurve

universe u

namespace DCAG.PicardFunctor

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  [IsCurve k (B.inclusion.map f)] [Smooth (B.inclusion.map f)]

/-! ### The normalized subfunctor of a curve -/

section Normalized

variable [IsProjectiveVariety k (B.inclusion.map f)] (σ : Spec (.of k) ⟶ X)
  (hσ : σ ≫ B.inclusion.map f = 𝟙 _)

/-- The normalized subfunctor of the Picard functor of a smooth projective curve with a rational
point. It is an abbreviation, so that the results on `normalizedSubfunctor` apply. -/
abbrev curveNormalized : Subfunctor (picardFunctor B hX hk f) :=
  normalizedSubfunctor B hX hk f σ hσ (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ)

/-- The open of the points `t` of `T` with `H¹(X_t, L_t) = 0` and `dim H⁰(X_t, L_t) = 1`, where `L`
is an invertible module on `X_T` with class `ξ`, for a smooth projective curve `X`. -/
def curveNormalizedLocus (T : BigFppfOver B (Spec (.of k)) hk)
    (ξ : (picardFunctor B hX hk f).obj (op T)) : T.left.obj.Opens :=
  haveI := isSeparated_of_isProjectiveVariety B hX hk f
  haveI := isNoetherian_of_isProjectiveVariety B hX hk f
  normalizedLocus B hX hk f σ hσ (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ)
    (topologicalKrullDim_le_one_of_isCurve B hX hk f) T ξ

/-- A point `t` of `T` lies in `curveNormalizedLocus` if and only if `H¹(X_t, L_t) = 0` and
`dim H⁰(X_t, L_t) = 1`. -/
theorem mem_curveNormalizedLocus_iff (T : BigFppfOver B (Spec (.of k)) hk)
    (ξ : (picardFunctor B hX hk f).obj (op T))
    (t : (BigFppfOver.toScheme B (Spec (.of k)) hk).obj T) :
    t ∈ curveNormalizedLocus B hX hk f σ hσ T ξ ↔
      fibreRank B hX hk f σ hσ (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ) T ξ t 1 = 0 ∧
        fibreRank B hX hk f σ hσ (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ) T ξ t 0 = 1 :=
  Iff.rfl

/-- **The normalized subfunctor of a curve is open**: the pullback of `ξ` along `h : T' ⟶ T` lies in
it if and only if the image of `h` lies in `curveNormalizedLocus`. -/
theorem map_mem_curveNormalized_iff {T T' : BigFppfOver B (Spec (.of k)) hk} (h : T' ⟶ T)
    (ξ : (picardFunctor B hX hk f).obj (op T)) :
    (picardFunctor B hX hk f).map h.op ξ ∈ (curveNormalized B hX hk f σ hσ).obj (op T') ↔
      Set.range ⇑((BigFppfOver.toScheme B (Spec (.of k)) hk).map h) ⊆
        (curveNormalizedLocus B hX hk f σ hσ T ξ : Set T.left.obj) :=
  have := isSeparated_of_isProjectiveVariety B hX hk f
  have := isNoetherian_of_isProjectiveVariety B hX hk f
  (map_mem_normalizedSubfunctor_iff B hX hk f σ hσ _
    (topologicalKrullDim_le_one_of_isCurve B hX hk f)
    h ξ).trans Set.range_subset_iff.symm

end Normalized

variable [IsProper (B.inclusion.map f)]

/-! ### The class of a divisor -/

/-- The class of `𝒪(D)` in the Picard functor, for a relative effective divisor `D` of degree `d`
on `X_T`. It is an abbreviation, so that the results on `toPicardFunctorHom` apply. -/
abbrev familyClass {d : ℕ} (T : BigFppfOver B (Spec (.of k)) hk)
    (D : DCAG.Hilbert.HilbertFamily (Over.mk (B.inclusion.map f))
      (Over.mk (B.inclusion.map T.hom)) d) : (picardFunctor B hX hk f).obj (op T) :=
  toPicardFunctorHom B hX hk f T D.picardClass

section Classes

variable [IsProjectiveVariety k (B.inclusion.map f)] (σ : Spec (.of k) ⟶ X)
  (hσ : σ ≫ B.inclusion.map f = 𝟙 _)

include σ hσ in
/-- **Relative effective divisors `D₁` and `D₂` with the same normalized class in the Picard functor
are equal.** -/
theorem familyClass_injective {d : ℕ} (T : BigFppfOver B (Spec (.of k)) hk)
    (D₁ D₂ : DCAG.Hilbert.HilbertFamily (Over.mk (B.inclusion.map f))
      (Over.mk (B.inclusion.map T.hom)) d)
    (h : familyClass B hX hk f T D₁ = familyClass B hX hk f T D₂)
    (hmem : familyClass B hX hk f T D₁ ∈ (curveNormalized B hX hk f σ hσ).obj (op T)) :
    D₁ = D₂ := by
  obtain ⟨N, hN⟩ := exists_eq_add_of_toPicardFunctorHom_eq B hX hk f σ hσ
    (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ) T h
  have hrank t n := (fibreRank_toPicardFunctorHom B hX hk f σ hσ
    (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ) T D₁.picardClass t n).trans
      (classFibreRank_picardClass _ _
        (DCAG.Divisors.isInvertible_invertibleSheaf_picard D₁.ideal) t n)
  exact eq_of_picardClass_eq_add (B.inclusion.map f) (B.inclusion.map T.hom) D₁ D₂ N hN
    (fun t ↦ (hrank t 1).symm.trans (hmem t).1) fun t ↦ (hrank t 0).symm.trans (hmem t).2

include σ hσ in
/-- **A normalized element of the Picard functor is locally the class of a relative effective
divisor of degree `g`.** -/
theorem exists_familyClass_eq_map [GeometricallyIrreducible (B.inclusion.map f)]
    (T : BigFppfOver B (Spec (.of k)) hk) (ξ : (picardFunctor B hX hk f).obj (op T))
    (hξ : ξ ∈ (curveNormalized B hX hk f σ hσ).obj (op T))
    (t : (BigFppfOver.toScheme B (Spec (.of k)) hk).obj T) :
    ∃ (O : T.left.obj.Opens) (_ : t ∈ O) (D : DCAG.Hilbert.HilbertFamily
        (Over.mk (B.inclusion.map f))
        (Over.mk (B.inclusion.map (BigFppfOver.openSubObj B _ hk T O).hom))
        (genus (B.inclusion.map f))),
      familyClass B hX hk f _ D =
        (picardFunctor B hX hk f).map (BigFppfOver.openSubHom B _ hk T O).op ξ := by
  obtain ⟨x, rfl⟩ := surjective_toPicardFunctorHom B hX hk f σ hσ
    (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ) T ξ
  have hrank := fibreRank_toPicardFunctorHom B hX hk f σ hσ
    (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ) T x
  obtain ⟨O, ht, D, hD⟩ := exists_hilbertFamily_picardClass_eq (B.inclusion.map f)
    (B.inclusion.map T.hom) x (fun t ↦ (hrank t 1).symm.trans (hξ t).1)
    (fun t ↦ (hrank t 0).symm.trans (hξ t).2) t
  exact ⟨O, ht, D, (congrArg (toPicardFunctorHom B hX hk f (BigFppfOver.openSubObj B _ hk T O))
    hD).trans (map_toPicardFunctorHom B hX hk f (BigFppfOver.openSubHom B _ hk T O) x).symm⟩

end Classes

/-! ### The universal divisor -/

section Universal

variable (H : BigFppfOver B (Spec (.of k)) hk)
  (hH : DCAG.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk (B.inclusion.map f))
    (Over.mk (B.inclusion.map H.hom)) (genus (B.inclusion.map f)))

/-- The class of `𝒪(D)` in the Picard functor for the universal divisor `D` of degree `g`. It is an
abbreviation, so that the results on `familyClass` apply. -/
abbrev universalClass : (picardFunctor B hX hk f).obj (op H) :=
  familyClass B hX hk f H (hH.family (𝟙 _))

omit [IsProper (B.inclusion.map f)] in
/-- The pullback of the universal class along a morphism `m : T ⟶ H` is the class of the divisor
given by `m`. -/
theorem familyClass_family {T : BigFppfOver B (Spec (.of k)) hk} (m : T ⟶ H) :
    familyClass B hX hk f T (hH.family (testMap B hk m)) =
      (picardFunctor B hX hk f).map m.op (universalClass B hX hk f H hH) := by
  rw [familyClass, ← DCAG.AbelMap.picardMap_universal B hX hk f H hH m]
  exact (map_toPicardFunctorHom B hX hk f m _).symm

/-- The morphism `T ⟶ H` given by a relative effective divisor of degree `g` on `X_T`. -/
def familyHom {T : BigFppfOver B (Spec (.of k)) hk}
    (D : DCAG.Hilbert.HilbertFamily (Over.mk (B.inclusion.map f))
      (Over.mk (B.inclusion.map T.hom)) (genus (B.inclusion.map f))) : T ⟶ H :=
  Over.homMk (B.inclusion.preimage (hH.family.symm D).left) (B.inclusion.map_injective <| by
    rw [Functor.map_comp, Functor.map_preimage]
    exact Over.w (hH.family.symm D))

omit [IsCurve k (B.inclusion.map f)] [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)] in
/-- The divisor given by the morphism `familyHom D` is `D`. -/
theorem family_testMap_familyHom {T : BigFppfOver B (Spec (.of k)) hk}
    (D : DCAG.Hilbert.HilbertFamily (Over.mk (B.inclusion.map f))
      (Over.mk (B.inclusion.map T.hom)) (genus (B.inclusion.map f))) :
    hH.family (testMap B hk (familyHom B hX hk f H hH D)) = D := by
  have h : testMap B hk (familyHom B hX hk f H hH D) = hH.family.symm D :=
    Over.OverMorphism.ext (B.inclusion.map_preimage _)
  rw [h, Equiv.apply_symm_apply]

end Universal

/-! ### Representability of the normalized subfunctor -/

section Representable

variable [IsProjectiveVariety k (B.inclusion.map f)] (σ : Spec (.of k) ⟶ X)
  (hσ : σ ≫ B.inclusion.map f = 𝟙 _) (H : BigFppfOver B (Spec (.of k)) hk)
  (hH : DCAG.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk (B.inclusion.map f))
    (Over.mk (B.inclusion.map H.hom)) (genus (B.inclusion.map f)))

include σ hσ in
/-- Two morphisms `T ⟶ H` are equal if the pullbacks of the universal class along them are equal and
normalized. -/
theorem eq_of_map_universalClass_eq {T : BigFppfOver B (Spec (.of k)) hk} (m m' : T ⟶ H)
    (h : (picardFunctor B hX hk f).map m.op (universalClass B hX hk f H hH) =
      (picardFunctor B hX hk f).map m'.op (universalClass B hX hk f H hH))
    (hmem : (picardFunctor B hX hk f).map m.op (universalClass B hX hk f H hH) ∈
      (curveNormalized B hX hk f σ hσ).obj (op T)) : m = m' := by
  rw [← familyClass_family] at h hmem
  rw [← familyClass_family] at h
  exact BigFppfOver.map_toScheme_injective B _ hk (congrArg CommaMorphism.left
    (hH.family.injective (familyClass_injective B hX hk f σ hσ T _ _ h hmem)))

include σ hσ in
/-- **Every normalized element of the Picard functor is the pullback of the universal class** along
a morphism to `H`: locally it is the class of a divisor, and the morphisms to `H` given by these
divisors glue, since they are unique. -/
theorem exists_map_universalClass_eq [GeometricallyIrreducible (B.inclusion.map f)]
    (T : BigFppfOver B (Spec (.of k)) hk) (ξ : (picardFunctor B hX hk f).obj (op T))
    (hξ : ξ ∈ (curveNormalized B hX hk f σ hσ).obj (op T)) :
    ∃ m : T ⟶ H, (picardFunctor B hX hk f).map m.op (universalClass B hX hk f H hH) = ξ := by
  choose O hO D hD using exists_familyClass_eq_map B hX hk f σ hσ T ξ hξ
  let m t := familyHom B hX hk f H hH (D t)
  let j t := BigFppfOver.openSubHom B _ hk T (O t)
  have hm t : (picardFunctor B hX hk f).map (m t).op (universalClass B hX hk f H hH) =
      (picardFunctor B hX hk f).map (j t).op ξ := by
    rw [← familyClass_family, family_testMap_familyHom, hD]
  have hj : Sieve.ofArrows _ j ∈ BigFppfOver.topology B _ hk T :=
    BigFppfOver.ofArrows_mem_topology_of_isOpenImmersion B _ hk j
      (fun t ↦ inferInstanceAs (IsOpenImmersion (O t).ι))
      fun t ↦ ⟨t, (O t).range_ι.superset (hO t)⟩
  have hc {V} t (a : V ⟶ _) :
      (picardFunctor B hX hk f).map (a ≫ m t).op (universalClass B hX hk f H hH) =
        (picardFunctor B hX hk f).map (a ≫ j t).op ξ := by
    rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hm]
  have hs := (Presieve.isSheafFor_iff_generate _).2
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj H) _ hj)
  obtain ⟨n, hn, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 hs m fun s t V a b hab ↦
    eq_of_map_universalClass_eq B hX hk f σ hσ H hH (a ≫ m s) (b ≫ m t)
      (by rw [hc, hc, hab]) (by rw [hc]; exact (curveNormalized B hX hk f σ hσ).map (a ≫ j s).op hξ)
  refine ⟨n, eq_of_forall_map_eq B hX hk f j hj fun t ↦ ?_⟩
  rw [← Functor.map_comp_apply, ← op_comp, ← hm]
  exact congrArg (fun a : _ ⟶ H ↦ (picardFunctor B hX hk f).map a.op _) (hn t)

/-- The open `W` of the Hilbert scheme `H` on which the universal class is normalized, as an object
of the site. It is an abbreviation, so that the results on `BigFppfOver.openSubObj` apply. -/
abbrev normalizedHilbertOpen : BigFppfOver B (Spec (.of k)) hk :=
  BigFppfOver.openSubObj B _ hk H
    (curveNormalizedLocus B hX hk f σ hσ H (universalClass B hX hk f H hH))

/-- The element of the normalized subfunctor given by a morphism `T ⟶ W`: the pullback of the
universal class. -/
def normalizedHilbertPoint {T : BigFppfOver B (Spec (.of k)) hk}
    (a : T ⟶ normalizedHilbertOpen B hX hk f σ hσ H hH) :
    (curveNormalized B hX hk f σ hσ).toFunctor.obj (op T) :=
  ⟨(picardFunctor B hX hk f).map (a ≫ BigFppfOver.openSubHom B _ hk H _).op
      (universalClass B hX hk f H hH),
    (map_mem_curveNormalized_iff B hX hk f σ hσ _ _).2
      ((BigFppfOver.exists_comp_openSubHom_eq_iff B _ hk H _ _).1 ⟨a, rfl⟩)⟩

/-- The morphisms `T ⟶ W` correspond to the elements of the normalized subfunctor over `T`. -/
theorem normalizedHilbertPoint_bijective [GeometricallyIrreducible (B.inclusion.map f)]
    (T : BigFppfOver B (Spec (.of k)) hk) :
    Function.Bijective (normalizedHilbertPoint B hX hk f σ hσ H hH (T := T)) := by
  refine ⟨fun a b h ↦ (cancel_mono (BigFppfOver.openSubHom B _ hk H _)).1
    (eq_of_map_universalClass_eq B hX hk f σ hσ H hH _ _ (congrArg Subtype.val h)
      (normalizedHilbertPoint B hX hk f σ hσ H hH a).2), fun x ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_map_universalClass_eq B hX hk f σ hσ H hH T x.1 x.2
  obtain ⟨a, ha⟩ := (BigFppfOver.exists_comp_openSubHom_eq_iff B _ hk H _ m).2
    ((map_mem_curveNormalized_iff B hX hk f σ hσ m _).1 (hm.symm ▸ x.2))
  exact ⟨a, Subtype.ext ((congrArg (fun a : T ⟶ H ↦ (picardFunctor B hX hk f).map a.op
    (universalClass B hX hk f H hH)) ha).trans hm)⟩

/-- **The open `W` of the Hilbert scheme `Hilb^g_{X/k}` represents the normalized subfunctor of the
Picard functor.** -/
@[stacks 0B9X "for the subfunctor defined by the cohomology of the fibres"]
def normalizedRepresentableBy [GeometricallyIrreducible (B.inclusion.map f)] :
    (curveNormalized B hX hk f σ hσ).toFunctor.RepresentableBy
      (normalizedHilbertOpen B hX hk f σ hσ H hH) where
  homEquiv := Equiv.ofBijective _ (normalizedHilbertPoint_bijective B hX hk f σ hσ H hH _)
  homEquiv_comp g a := by
    refine Subtype.ext ?_
    change (picardFunctor B hX hk f).map ((g ≫ a) ≫ _).op _ =
      (picardFunctor B hX hk f).map g.op ((picardFunctor B hX hk f).map (a ≫ _).op _)
    rw [Category.assoc, op_comp, Functor.map_comp_apply]

end Representable

end DCAG.PicardFunctor
