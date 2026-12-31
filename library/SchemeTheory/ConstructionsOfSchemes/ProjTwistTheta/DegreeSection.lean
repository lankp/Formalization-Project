/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistTheta/DegreeSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.Twist
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection

/-!
# The comparison maps on twists and homogeneous global sections

Let `ψ : A → B` be a homomorphism of nonnegatively graded rings, `U(ψ) ⊆ Proj B` its domain of
definition and `r_ψ : U(ψ) → Proj A` the induced morphism. The comparison map `r_ψ^* 𝒪(n) →
𝒪(n)|_{U(ψ)}` carries the global section of a homogeneous element `a` of degree `n` to the one of `ψ
a`, which is the first part of [Stacks, Tag 01MY].

## Main results

* `twistPushforwardMap_degreeSection_val`: the adjoint form of the comparison map on the `n`-th
  twist sends the global section of a homogeneous element `a` of degree `n` to the section with
  value `ψ a / 1` at every point.
* `twistPushforwardMap_degreeSection`: the adjoint form of the comparison map on the `n`-th twist
  carries the global section of a homogeneous element `a` of degree `n` to the restriction of the
  global section of `ψ a` to the domain of definition.
* `twistMap_degreeSection`: [Stacks, Tag 01MY (1)] on homogeneous global sections: the comparison
  map on the `n`-th twist carries the pullback of the global section of a homogeneous element `a` of
  degree `n` to the restriction of the global section of `ψ a`.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
-/

@[expose] public noncomputable section

open AlgebraicGeometry HomogeneousIdeal HomogeneousLocalization TopologicalSpace CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistSections DCAG.AlgebraicGeometry.ProjTwistCompare

namespace DCAG.AlgebraicGeometry.ProjTwistTheta

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u w w'

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-! ### The pointwise computation -/

/-- The adjoint form of the comparison map on the `n`-th twist sends the global section of a
homogeneous element `a` of degree `n` to the section with value `ψ a / 1` at every point. -/
theorem twistPushforwardMap_degreeSection_val (ψ : 𝒜 →+*ᵍ ℬ) (n : ℕ) (a : 𝒜 n)
    (z : ↑((mapDomain 𝒜 ℬ ψ).ι ''ᵁ
      (mapHom 𝒜 ℬ ψ ⁻¹ᵁ (⊤ : (AlgebraicGeometry.Proj 𝒜).Opens)))) :
    (((twistPushforwardMap 𝒜 ℬ ψ (n : ℤ)).val.app (.op ⊤)).hom'
        (degreeSection 𝒜 n a)).1 z =
      LocalizedModule.mk ((ψ a : B)) 1 := by
  have hone : (ψ (1 : A)) = 1 := map_one ψ
  have hs : (1 : A) ∉ (basePoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z)).asHomogeneousIdeal.toIdeal :=
    (basePoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z)).isPrime.one_notMem
  have hψs : (ψ (1 : A)) ∉
      (ambientPoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z)).asHomogeneousIdeal.toIdeal := by
    rw [hone]
    exact (ambientPoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z)).isPrime.one_notMem
  refine Eq.trans
    (twistPushforwardMap_app_val 𝒜 ℬ ψ (n : ℤ) (.op ⊤) (degreeSection 𝒜 n a) z) ?_
  refine Eq.trans (congrArg (twistFibreMap 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z))
    (degreeSection_apply 𝒜 n a
      ⟨basePoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z), liftPt_mem 𝒜 ℬ ψ z⟩)) ?_
  refine Eq.trans
    (twistFibreMap_mk 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z) (a : A) 1 hs hψs) ?_
  exact congrArg (fun s ↦ LocalizedModule.mk (M := B) (ψ (a : A)) s)
    (Subtype.ext hone :
      (⟨ψ (1 : A), hψs⟩ :
          (ambientPoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z)).asHomogeneousIdeal.toIdeal.primeCompl) = 1)

/-- The restriction to the domain of definition of the global section of a homogeneous element `b`
of degree `n` has value `b / 1` at every point. -/
theorem restrictUnit_degreeSection_val (ψ : 𝒜 →+*ᵍ ℬ) (n : ℕ) (b : ℬ n)
    (z : ↑((mapDomain 𝒜 ℬ ψ).ι ''ᵁ
      (mapHom 𝒜 ℬ ψ ⁻¹ᵁ (⊤ : (AlgebraicGeometry.Proj 𝒜).Opens)))) :
    ((((Scheme.Modules.restrictAdjunction (mapDomain 𝒜 ℬ ψ).ι).unit.app
          (twistingSheaf ℬ (n : ℤ))).val.app (.op ⊤)).hom'
        (degreeSection ℬ n b)).1 z =
      LocalizedModule.mk ((b : B)) 1 :=
  degreeSection_apply ℬ n b ⟨z.1, trivial⟩

/-- The adjoint form of the comparison map on the `n`-th twist carries the global section of a
homogeneous element `a` of degree `n` to the restriction of the global section of `ψ a` to the
domain of definition. -/
theorem twistPushforwardMap_degreeSection (ψ : 𝒜 →+*ᵍ ℬ) (n : ℕ) (a : 𝒜 n) :
    ((twistPushforwardMap 𝒜 ℬ ψ (n : ℤ)).val.app (.op ⊤)).hom' (degreeSection 𝒜 n a) =
      (((Scheme.Modules.restrictAdjunction (mapDomain 𝒜 ℬ ψ).ι).unit.app
          (twistingSheaf ℬ (n : ℤ))).val.app (.op ⊤)).hom'
        (degreeSection ℬ n ⟨ψ a, ψ.map_mem a.2⟩) :=
  Subtype.ext (funext fun z ↦
    (twistPushforwardMap_degreeSection_val 𝒜 ℬ ψ n a z).trans
      (restrictUnit_degreeSection_val 𝒜 ℬ ψ n ⟨ψ a, ψ.map_mem a.2⟩ z).symm)

/-! ### The two adjunction coherences -/

/-- The unit of the pullback--pushforward adjunction followed by the pushforward of the comparison
map on the `n`-th twist is the adjoint form of that comparison map, followed by the pushforward of
the identification of restriction with pullback. -/
theorem unit_comp_map_twistMap (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) :
    (Scheme.Modules.pullbackPushforwardAdjunction (mapHom 𝒜 ℬ ψ)).unit.app
        (twistingSheaf 𝒜 n) ≫
      (Scheme.Modules.pushforward (mapHom 𝒜 ℬ ψ)).map (twistMap 𝒜 ℬ ψ n) =
    twistPushforwardMap 𝒜 ℬ ψ n ≫ (Scheme.Modules.pushforward (mapHom 𝒜 ℬ ψ)).map
      ((Scheme.Modules.restrictFunctorIsoPullback (mapDomain 𝒜 ℬ ψ).ι).hom.app
        (twistingSheaf ℬ n)) := by
  have hmap : (Scheme.Modules.pushforward (mapHom 𝒜 ℬ ψ)).map (twistMap 𝒜 ℬ ψ n) =
      (Scheme.Modules.pushforward (mapHom 𝒜 ℬ ψ)).map
          (((Scheme.Modules.pullbackPushforwardAdjunction (mapHom 𝒜 ℬ ψ)).homEquiv
            (twistingSheaf 𝒜 n) _).symm (twistPushforwardMap 𝒜 ℬ ψ n)) ≫
        (Scheme.Modules.pushforward (mapHom 𝒜 ℬ ψ)).map
          ((Scheme.Modules.restrictFunctorIsoPullback (mapDomain 𝒜 ℬ ψ).ι).hom.app
            (twistingSheaf ℬ n)) :=
    Functor.map_comp _ _ _
  have hu : (Scheme.Modules.pullbackPushforwardAdjunction (mapHom 𝒜 ℬ ψ)).unit.app
        (twistingSheaf 𝒜 n) ≫
      (Scheme.Modules.pushforward (mapHom 𝒜 ℬ ψ)).map
        (((Scheme.Modules.pullbackPushforwardAdjunction (mapHom 𝒜 ℬ ψ)).homEquiv
          (twistingSheaf 𝒜 n) _).symm (twistPushforwardMap 𝒜 ℬ ψ n)) =
      twistPushforwardMap 𝒜 ℬ ψ n :=
    (Adjunction.homEquiv_unit (Scheme.Modules.pullbackPushforwardAdjunction (mapHom 𝒜 ℬ ψ))
      _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  refine Eq.trans (congrArg (fun k ↦
    (Scheme.Modules.pullbackPushforwardAdjunction (mapHom 𝒜 ℬ ψ)).unit.app
      (twistingSheaf 𝒜 n) ≫ k) hmap) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  exact congrArg (fun k ↦ k ≫ (Scheme.Modules.pushforward (mapHom 𝒜 ℬ ψ)).map
    ((Scheme.Modules.restrictFunctorIsoPullback (mapDomain 𝒜 ℬ ψ).ι).hom.app
      (twistingSheaf ℬ n))) hu

/-- The unit of the restriction adjunction followed by the pushforward of the identification of
restriction with pullback is the unit of the pullback--pushforward adjunction. -/
theorem restrictUnit_comp_map_restrictFunctorIsoPullback {X Y : Scheme.{u}} (g : X ⟶ Y)
    [IsOpenImmersion g] (M : Y.Modules) :
    (Scheme.Modules.restrictAdjunction g).unit.app M ≫
        (Scheme.Modules.pushforward g).map
          ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app M) =
      (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction g)
    (Scheme.Modules.pullbackPushforwardAdjunction g) M

/-- Equal morphisms of modules agree on global sections. -/
private theorem hom_app_top_congr {X : Scheme.{u}} {M N : X.Modules} {f g : M ⟶ N} (h : f = g)
    (s : M.val.obj (.op ⊤)) : (f.val.app (.op ⊤)).hom' s = (g.val.app (.op ⊤)).hom' s := by
  subst h
  rfl

/-! ### The global sections of homogeneous elements -/

/-- [Stacks, Tag 01MY (1)] on homogeneous global sections: the comparison map on the `n`-th twist
carries the pullback of the global section of a homogeneous element `a` of degree `n` to the
restriction of the global section of `ψ a`. -/
@[stacks 01MY "part (1), homogeneous global sections"]
theorem twistMap_degreeSection (ψ : 𝒜 →+*ᵍ ℬ) (n : ℕ) (a : 𝒜 n) :
    ((projMapData 𝒜 ℬ ψ).twistMap (n : ℤ)).val.app (.op ⊤)
      (((Scheme.Modules.pullbackPushforwardAdjunction (projMapData 𝒜 ℬ ψ).hom).unit.app
        (twistingSheaf 𝒜 (n : ℤ))).val.app (.op ⊤)
          (degreeSection 𝒜 n a)) =
    ((Scheme.Modules.pullbackPushforwardAdjunction (mapDomain 𝒜 ℬ ψ).ι).unit.app
      (twistingSheaf ℬ (n : ℤ))).val.app (.op ⊤)
        (degreeSection ℬ n ⟨ψ a, ψ.map_mem a.2⟩) := by
  refine Eq.trans (hom_app_top_congr (unit_comp_map_twistMap 𝒜 ℬ ψ (n : ℤ)) _) ?_
  refine Eq.trans (congrArg
    (((Scheme.Modules.restrictFunctorIsoPullback (mapDomain 𝒜 ℬ ψ).ι).hom.app
      (twistingSheaf ℬ (n : ℤ))).val.app (.op ⊤)).hom'
    (twistPushforwardMap_degreeSection 𝒜 ℬ ψ n a)) ?_
  exact hom_app_top_congr (restrictUnit_comp_map_restrictFunctorIsoPullback
    (mapDomain 𝒜 ℬ ψ).ι (twistingSheaf ℬ (n : ℤ))) _

end DCAG.AlgebraicGeometry.ProjTwistTheta

end
