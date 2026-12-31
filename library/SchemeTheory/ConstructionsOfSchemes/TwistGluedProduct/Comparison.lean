/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistGluedProduct/Comparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.NestedCocycleTail.Basic
public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.GluedTwist
public import SchemeTheory.ConstructionsOfSchemes.ThetaMultiplicative.Basic

/-!
# The isomorphisms of the twists respect products

Let `A` be a quasi-coherent graded algebra over a scheme `S`. The isomorphisms between the direct
images of the twists of `Proj A(U)` and `Proj A(W)` on the relative `Proj` respect the products
`𝒪(i) × 𝒪(j) ⟶ 𝒪(i + j)` and the unit section of `𝒪(0)`.

## Main results

* `chartLeg_twist_val`: the value at a point `y` of the image of a section `s` of `𝒪(n)` under
  `chartLeg` is the image of the value of `s` at the image of `y`.
* `chartLeg_absoluteTwistProduct`: the map `chartLeg` respects products of sections of the twists.
* `chartLeg_absoluteTwistUnit`: the map `chartLeg` respects the unit section.
* `cmpNested_mul`: for affine opens `W ⊆ U`, the isomorphism of the twists over the inverse image of
  `W` respects products.
* `cmpNested_one`: for affine opens `W ⊆ U`, the isomorphism of the twists over the inverse image of
  `W` respects the unit section.
* `meetLoc_mul`: the isomorphism of the twists of `Proj A(U)` and `Proj A(W)` through an affine open
  below `U` and `W` respects products.
* `meetLoc_one`: the isomorphism of the twists of `Proj A(U)` and `Proj A(W)` through an affine open
  below `U` and `W` respects the unit section.
* `cmpGen_mul`: the isomorphism of the twists of `Proj A(U)` and `Proj A(W)` respects products.
* `cmpGen_one`: the isomorphism of the twists of `Proj A(U)` and `Proj A(W)` respects the unit
  section.

## References

* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ChartTransNonNested
open DCAG.AlgebraicGeometry.ChartTransRelativeProj
open DCAG.AlgebraicGeometry.NestedCocycleReduction
open DCAG.AlgebraicGeometry.NestedCocycleTail
open DCAG.AlgebraicGeometry.ProjInclusionTwist
open DCAG.AlgebraicGeometry.ProjShared
open DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCocycle
open DCAG.AlgebraicGeometry.ProjTwistCompare
open DCAG.AlgebraicGeometry.PullbackUnit
open DCAG.AlgebraicGeometry.PushforwardCocycle
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjTwists

namespace DCAG.AlgebraicGeometry.TwistGluedProduct

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u w w'

/-! ### Generic readings on sections -/

/-- The isomorphism of the restriction with the pullback carries the restriction of a section to its
pullback. -/
theorem restrictIso_val_app_map {X Y : Scheme.{u}} (p : Y ⟶ X)
    [IsOpenImmersion p] (M : X.Modules) (T₀ : X.Opens)
    (i : p ''ᵁ (p ⁻¹ᵁ T₀) ⟶ T₀) (s : M.val.obj (op T₀)) :
    ((Scheme.Modules.restrictFunctorIsoPullback p).app M).hom.val.app (op (p ⁻¹ᵁ T₀))
        (M.val.map i.op s) = pullbackSectionOn p M T₀ s := by
  refine Eq.trans ?_ (pullbackSectionOn_eq_restrictIso p M T₀ s).symm
  refine congrArg (((Scheme.Modules.restrictFunctorIsoPullback p).app M).hom.val.app
    (op (p ⁻¹ᵁ T₀))) ?_
  exact (map_eq_map M.val i.op (homOfLE (p.image_preimage_le T₀)).op s).trans
    (restrictAdjunction_unit_val_app p M T₀ s).symm

/-- The adjoint of `φ : p^* M ⟶ N` carries a section `s` to the image of its pullback under `φ`. -/
theorem transpose_val_app {X Y : Scheme.{u}} (p : Y ⟶ X) (M : X.Modules)
    {N : Y.Modules} (φ : (Scheme.Modules.pullback p).obj M ⟶ N) (T₀ : X.Opens)
    (s : M.val.obj (op T₀)) :
    (transpose p M φ).val.app (op T₀) s =
      φ.val.app (op (p ⁻¹ᵁ T₀)) (pullbackSectionOn p M T₀ s) := rfl

/-- The morphism from the restriction of `M` defined by `φ : p^* M ⟶ N` carries the restriction of a
section to its image under the adjoint of `φ`. -/
theorem restrict_val_app_eq_transpose {X Y : Scheme.{u}} (p : Y ⟶ X)
    [IsOpenImmersion p] {M : X.Modules} {N : Y.Modules}
    (φ : (Scheme.Modules.pullback p).obj M ⟶ N)
    (e : (Scheme.Modules.restrictFunctor p).obj M ⟶ N)
    (he : e = ((Scheme.Modules.restrictFunctorIsoPullback p).app M).hom ≫ φ)
    (T₀ : X.Opens) (i : p ''ᵁ (p ⁻¹ᵁ T₀) ⟶ T₀) (s : M.val.obj (op T₀)) :
    e.val.app (op (p ⁻¹ᵁ T₀)) (M.val.map i.op s)
      = (transpose p M φ).val.app (op T₀) s :=
  (comp_val_app_of _ φ he (p ⁻¹ᵁ T₀) (restrictIso_val_app_map p M T₀ i s)).trans
    (transpose_val_app p M φ T₀ s).symm

/-- The map `chartLeg` is restriction followed by the isomorphism. -/
theorem chartLeg_apply {X Y : Scheme.{u}} (g : Y ⟶ X) [IsOpenImmersion g] {M : X.Modules}
    {N : Y.Modules} (e : (Scheme.Modules.restrictFunctor g).obj M ≅ N) {T : Y.Opens}
    {T₀ : X.Opens} (j : g ''ᵁ T ⟶ T₀) (t : M.val.obj (op T₀)) :
    chartLeg g e j t = e.hom.val.app (op T) (M.val.map j.op t) := rfl

/-- Let `a`, `b` and `e` be isomorphisms with `e` followed by `b` equal to `a`. If `a` and `b`
respect products, so does `e`. -/
theorem isMul_of_model {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    {Mi Mj Mij Ni Nj Nij Qi Qj Qij : PresheafOfModules.{u} 𝒪} {W₀ V : Opens X} (hV : V ≤ W₀)
    (ei : TopCat.Sheaf.LocalModuleEquiv Mi Ni W₀)
    (ej : TopCat.Sheaf.LocalModuleEquiv Mj Nj W₀)
    (eij : TopCat.Sheaf.LocalModuleEquiv Mij Nij W₀)
    (bi : TopCat.Sheaf.LocalModuleEquiv Ni Qi W₀)
    (bj : TopCat.Sheaf.LocalModuleEquiv Nj Qj W₀)
    (bij : TopCat.Sheaf.LocalModuleEquiv Nij Qij W₀)
    (ai : TopCat.Sheaf.LocalModuleEquiv Mi Qi W₀)
    (aj : TopCat.Sheaf.LocalModuleEquiv Mj Qj W₀)
    (aij : TopCat.Sheaf.LocalModuleEquiv Mij Qij W₀)
    (pM : Mi.obj (op V) → Mj.obj (op V) → Mij.obj (op V))
    (pN : Ni.obj (op V) → Nj.obj (op V) → Nij.obj (op V))
    (pQ : Qi.obj (op V) → Qj.obj (op V) → Qij.obj (op V))
    (hi : IsComposite ei bi ai V hV hV) (hj : IsComposite ej bj aj V hV hV)
    (hij : IsComposite eij bij aij V hV hV)
    (hA : ∀ x y, aij.app V hV (pM x y) = pQ (ai.app V hV x) (aj.app V hV y))
    (hB : ∀ u v, bij.app V hV (pN u v) = pQ (bi.app V hV u) (bj.app V hV v))
    (x : Mi.obj (op V)) (y : Mj.obj (op V)) :
    eij.app V hV (pM x y) = pN (ei.app V hV x) (ej.app V hV y) :=
  (bij.app V hV).injective (((hij (pM x y)).trans (hA x y)).trans
    ((congrArg₂ pQ (hi x) (hj y)).symm.trans (hB (ei.app V hV x) (ej.app V hV y)).symm))

/-- Let `a`, `b` and `e` be isomorphisms with `e` followed by `b` equal to `a`. If `a` and `b`
respect the unit sections, so does `e`. -/
theorem isOne_of_model {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    {M N Q : PresheafOfModules.{u} 𝒪} {W₀ V : Opens X} (hV : V ≤ W₀)
    (e : TopCat.Sheaf.LocalModuleEquiv M N W₀) (b : TopCat.Sheaf.LocalModuleEquiv N Q W₀)
    (a : TopCat.Sheaf.LocalModuleEquiv M Q W₀) (uM : M.obj (op V)) (uN : N.obj (op V))
    (uQ : Q.obj (op V)) (hc : IsComposite e b a V hV hV) (hA : a.app V hV uM = uQ)
    (hB : b.app V hV uN = uQ) : e.app V hV uM = uN :=
  (b.app V hV).injective ((hc uM).trans (hA.trans hB.symm))

/-! ### Products and restriction -/

section Pointwise

variable {R : Type u} {σ : Type w} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{u}} (g : AlgebraicGeometry.Proj 𝒜 ⟶ X)

/-- Restriction of a section of the direct image of `𝒪(n)` does not change its values. -/
theorem push_resLE_val (n : ℤ) {V V' : X.Opens} (hV : V' ≤ V)
    (x : (pushforwardVal g (twistingSheaf 𝒜 n)).obj (op V)) (y : ↥(g ⁻¹ᵁ V')) :
    ((pushforwardVal g (twistingSheaf 𝒜 n)).resLE hV x).1 y = x.1 ⟨y.1, hV y.2⟩ := rfl

/-- The product of sections of `𝒪(i)` and `𝒪(j)` commutes with restriction in the direct images. -/
theorem push_resLE_product (i j : ℤ) {V V' : X.Opens} (hV : V' ≤ V)
    (a : (twistingSheaf 𝒜 i).val.obj (op (g ⁻¹ᵁ V)))
    (b : (twistingSheaf 𝒜 j).val.obj (op (g ⁻¹ᵁ V))) :
    (pushforwardVal g (twistingSheaf 𝒜 (i + j))).resLE hV
        (absoluteTwistProduct 𝒜 i j (g ⁻¹ᵁ V) a b)
      = absoluteTwistProduct 𝒜 i j (g ⁻¹ᵁ V')
          ((pushforwardVal g (twistingSheaf 𝒜 i)).resLE hV a)
          ((pushforwardVal g (twistingSheaf 𝒜 j)).resLE hV b) := by
  refine Subtype.ext (funext fun y ↦ ?_)
  refine Eq.trans (push_resLE_val 𝒜 g (i + j) hV _ y) ?_
  refine Eq.trans (TwistRigidity.absoluteTwistProduct_apply 𝒜 i j (g ⁻¹ᵁ V) a b
    ⟨y.1, hV y.2⟩) ?_
  refine Eq.trans ?_ (TwistRigidity.absoluteTwistProduct_apply 𝒜 i j (g ⁻¹ᵁ V') _ _ y).symm
  exact congrArg₂ (· * ·) (push_resLE_val 𝒜 g i hV a y).symm (push_resLE_val 𝒜 g j hV b y).symm

/-- The restriction of the unit section of the direct image of `𝒪(0)` is the unit section. -/
theorem push_resLE_unit {V V' : X.Opens} (hV : V' ≤ V) :
    (pushforwardVal g (twistingSheaf 𝒜 0)).resLE hV (absoluteTwistUnit 𝒜 (g ⁻¹ᵁ V))
      = absoluteTwistUnit 𝒜 (g ⁻¹ᵁ V') := by
  refine Subtype.ext (funext fun y ↦ ?_)
  refine Eq.trans (push_resLE_val 𝒜 g 0 hV _ y) ?_
  refine Eq.trans (ThetaMultiplicative.absoluteTwistUnit_apply 𝒜 (g ⁻¹ᵁ V) ⟨y.1, hV y.2⟩) ?_
  exact (ThetaMultiplicative.absoluteTwistUnit_apply 𝒜 (g ⁻¹ᵁ V') y).symm

end Pointwise

/-! ### The isomorphism of the restriction of `𝒪(n)` -/

section Graded

/-! In this section `g : Proj ℬ ⟶ Proj 𝒜` is an open immersion defined by a graded homomorphism `ψ`,
and `e n` is the isomorphism of the restriction of `𝒪(n)` with `𝒪(n)` which corresponds to the
morphism into the direct image defined by `ψ`. -/

variable {R R' : Type u} {σ : Type w} {τ : Type w'} [CommRing R] [CommRing R'] [SetLike σ R]
  [AddSubgroupClass σ R] [SetLike τ R'] [AddSubgroupClass τ R'] (𝒜 : ℕ → σ) (ℬ : ℕ → τ)
  [GradedRing 𝒜] [GradedRing ℬ] (ψ : 𝒜 →+*ᵍ ℬ)
  (p : AlgebraicGeometry.Proj ℬ ⟶ (mapDomain 𝒜 ℬ ψ).toScheme)
  (g : AlgebraicGeometry.Proj ℬ ⟶ AlgebraicGeometry.Proj 𝒜) [IsOpenImmersion g]
  (hg : p ≫ mapHom 𝒜 ℬ ψ = g) (hpi : p ≫ (mapDomain 𝒜 ℬ ψ).ι = 𝟙 (AlgebraicGeometry.Proj ℬ))
  (φ : ∀ n : ℤ, (Scheme.Modules.pullback g).obj (twistingSheaf 𝒜 n) ⟶ twistingSheaf ℬ n)
  (hφ : ∀ n : ℤ, transpose g (twistingSheaf 𝒜 n) (φ n) =
    twistTranspose p (projMapData 𝒜 ℬ ψ).hom (mapDomain 𝒜 ℬ ψ).ι g hg hpi
      (twistingSheaf 𝒜 n) (twistingSheaf ℬ n) ((projMapData 𝒜 ℬ ψ).twistMap n))
  (e : ∀ n : ℤ, (Scheme.Modules.restrictFunctor g).obj (twistingSheaf 𝒜 n) ≅ twistingSheaf ℬ n)
  (he : ∀ n : ℤ, (e n).hom =
    ((Scheme.Modules.restrictFunctorIsoPullback g).app (twistingSheaf 𝒜 n)).hom ≫ φ n)
  {T : (AlgebraicGeometry.Proj ℬ).Opens} {T₀ : (AlgebraicGeometry.Proj 𝒜).Opens}

include hg hpi hφ he in
/-- The value at a point `y` of the image of a section `s` of `𝒪(n)` under `chartLeg` is the image
of the value of `s` at the image of `y`. -/
theorem chartLeg_twist_val (n : ℤ) (hq : T = g ⁻¹ᵁ T₀) (j : g ''ᵁ T ⟶ T₀)
    (s : (twistingSheaf 𝒜 n).val.obj (op T₀)) (y : ↥T)
    (hm : (y.1 : AlgebraicGeometry.Proj ℬ) ∈ mapDomain 𝒜 ℬ ψ)
    (hbp : basePoint 𝒜 ℬ ψ ⟨y.1, hm⟩ ∈ T₀) :
    (chartLeg g (e n) j s).1 y =
      twistFibreMap 𝒜 ℬ ψ ⟨y.1, hm⟩ (s.1 ⟨basePoint 𝒜 ℬ ψ ⟨y.1, hm⟩, hbp⟩) := by
  subst hq
  refine (TwistRigidity.twist_val_congr ℬ ?_ y).trans
    (twistTranspose_app_val 𝒜 ℬ ψ p g hg hpi n T₀ s y hm hbp)
  exact (chartLeg_apply g (e n) j s).trans
    ((restrict_val_app_eq_transpose g (φ n) (e n).hom (he n) T₀ j s).trans
      (val_app_congr (hφ n) (op T₀) s))

include hg hpi in
/-- If the image of an open `T` of `Proj ℬ` lies in `T₀`, so does the image of every point of `T`.
-/
theorem basePoint_mem_of_image_le (j : g ''ᵁ T ⟶ T₀) (y : ↥T)
    (hm : (y.1 : AlgebraicGeometry.Proj ℬ) ∈ mapDomain 𝒜 ℬ ψ) :
    basePoint 𝒜 ℬ ψ ⟨y.1, hm⟩ ∈ T₀ := by
  rw [basePoint_of_section 𝒜 ℬ ψ p g hg hpi y.1 hm]
  exact j.le ⟨y.1, y.2, rfl⟩

include hg hpi hφ he in
/-- The map `chartLeg` respects products of sections of the twists. -/
theorem chartLeg_absoluteTwistProduct (i j : ℤ) (hq : T = g ⁻¹ᵁ T₀) (k : g ''ᵁ T ⟶ T₀)
    (a : (twistingSheaf 𝒜 i).val.obj (op T₀)) (b : (twistingSheaf 𝒜 j).val.obj (op T₀)) :
    chartLeg g (e (i + j)) k (absoluteTwistProduct 𝒜 i j T₀ a b) =
      absoluteTwistProduct ℬ i j T (chartLeg g (e i) k a) (chartLeg g (e j) k b) := by
  refine Subtype.ext (funext fun y ↦ ?_)
  have hm := mem_mapDomain_of_section 𝒜 ℬ ψ p hpi y.1
  have hbp := basePoint_mem_of_image_le 𝒜 ℬ ψ p g hg hpi k y hm
  have hv n s := chartLeg_twist_val 𝒜 ℬ ψ p g hg hpi φ hφ e he n hq k s y hm hbp
  refine (hv (i + j) _).trans ((congrArg (twistFibreMap 𝒜 ℬ ψ ⟨y.1, hm⟩)
    (TwistRigidity.absoluteTwistProduct_apply 𝒜 i j T₀ a b
      ⟨basePoint 𝒜 ℬ ψ ⟨y.1, hm⟩, hbp⟩)).trans ?_)
  refine (map_mul (twistFibreMap 𝒜 ℬ ψ ⟨y.1, hm⟩) _ _).trans ?_
  refine Eq.trans ?_ (TwistRigidity.absoluteTwistProduct_apply ℬ i j T _ _ y).symm
  exact congrArg₂ (· * ·) (hv i a).symm (hv j b).symm

include hg hpi hφ he in
/-- The map `chartLeg` respects the unit section. -/
theorem chartLeg_absoluteTwistUnit (hq : T = g ⁻¹ᵁ T₀) (k : g ''ᵁ T ⟶ T₀) :
    chartLeg g (e 0) k (absoluteTwistUnit 𝒜 T₀) = absoluteTwistUnit ℬ T := by
  refine Subtype.ext (funext fun y ↦ ?_)
  have hm := mem_mapDomain_of_section 𝒜 ℬ ψ p hpi y.1
  have hbp := basePoint_mem_of_image_le 𝒜 ℬ ψ p g hg hpi k y hm
  refine (chartLeg_twist_val 𝒜 ℬ ψ p g hg hpi φ hφ e he 0 hq k _ y hm hbp).trans ?_
  refine (congrArg (twistFibreMap 𝒜 ℬ ψ ⟨y.1, hm⟩)
    (ThetaMultiplicative.absoluteTwistUnit_apply 𝒜 T₀ ⟨basePoint 𝒜 ℬ ψ ⟨y.1, hm⟩, hbp⟩)).trans ?_
  exact (map_one (twistFibreMap 𝒜 ℬ ψ ⟨y.1, hm⟩)).trans
    (ThetaMultiplicative.absoluteTwistUnit_apply ℬ T y).symm

end Graded

section Chart

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (W U : S.Opens) (h : W ≤ U)
  (hW : IsAffineOpen W) (hU : IsAffineOpen U)

/-- The isomorphism `restrictTwistIso` is the isomorphism of the restriction with the pullback
followed by the isomorphism of the pullback of `𝒪(n)` with `𝒪(n)`. -/
theorem restrictTwistIso_hom_eq (n : ℤ) :
    (restrictTwistIso A W U h hW hU n).hom =
      ((Scheme.Modules.restrictFunctorIsoPullback
            (projInclusionMap A W U h hW hU)).app (twistingSheaf (A.grading U) n)).hom ≫
        (projInclusionTwistIso A W U h hW hU n).hom := rfl

/-- The restriction from `Proj A(U)` to `Proj A(W)` respects products of sections of the twists. -/
theorem chartLeg_restrictTwistIso_mul (i j : ℤ) {T : (AlgebraicGeometry.Proj (A.grading W)).Opens}
    {T₀ : (AlgebraicGeometry.Proj (A.grading U)).Opens}
    (hq : T = projInclusionMap A W U h hW hU ⁻¹ᵁ T₀)
    (k : projInclusionMap A W U h hW hU ''ᵁ T ⟶ T₀)
    (a : (twistingSheaf (A.grading U) i).val.obj (op T₀))
    (b : (twistingSheaf (A.grading U) j).val.obj (op T₀)) :
    chartLeg (projInclusionMap A W U h hW hU) (restrictTwistIso A W U h hW hU (i + j)) k
        (absoluteTwistProduct (A.grading U) i j T₀ a b) =
      absoluteTwistProduct (A.grading W) i j T
        (chartLeg (projInclusionMap A W U h hW hU) (restrictTwistIso A W U h hW hU i) k a)
        (chartLeg (projInclusionMap A W U h hW hU) (restrictTwistIso A W U h hW hU j) k b) :=
  chartLeg_absoluteTwistProduct (A.grading U) (A.grading W) (A.res h)
    (projInclusionTopSection A W U h hW hU)
    (projInclusionMap A W U h hW hU) (projInclusionMap_eq_comp A W U h hW hU)
    (projInclusionTopSection_ι A W U h hW hU)
    (fun n ↦ (projInclusionTwistIso A W U h hW hU n).hom)
    (transpose_projInclusionTwistIso A W U h hW hU) (restrictTwistIso A W U h hW hU)
    (restrictTwistIso_hom_eq A W U h hW hU) i j hq k a b

/-- The restriction from `Proj A(U)` to `Proj A(W)` respects the unit section. -/
theorem chartLeg_restrictTwistIso_one {T : (AlgebraicGeometry.Proj (A.grading W)).Opens}
    {T₀ : (AlgebraicGeometry.Proj (A.grading U)).Opens}
    (hq : T = projInclusionMap A W U h hW hU ⁻¹ᵁ T₀)
    (k : projInclusionMap A W U h hW hU ''ᵁ T ⟶ T₀) :
    chartLeg (projInclusionMap A W U h hW hU) (restrictTwistIso A W U h hW hU 0) k
        (absoluteTwistUnit (A.grading U) T₀) = absoluteTwistUnit (A.grading W) T :=
  chartLeg_absoluteTwistUnit (A.grading U) (A.grading W) (A.res h)
    (projInclusionTopSection A W U h hW hU)
    (projInclusionMap A W U h hW hU) (projInclusionMap_eq_comp A W U h hW hU)
    (projInclusionTopSection_ι A W U h hW hU)
    (fun n ↦ (projInclusionTwistIso A W U h hW hU n).hom)
    (transpose_projInclusionTwistIso A W U h hW hU) (restrictTwistIso A W U h hW hU)
    (restrictTwistIso_hom_eq A W U h hW hU) hq k

end Chart

/-! ### Two affine opens, one in the other -/

section Nested

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (W U : S.Opens) (h : W ≤ U)
  (hW : IsAffineOpen W) (hU : IsAffineOpen U)

/-- For affine opens `W ⊆ U`, the isomorphism of the twists over the inverse image of `W` respects
products. -/
theorem cmpNested_mul (i j : ℤ) (V : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W)
    (a : (twistingSheaf (A.grading U) i).val.obj
      (op ((relativeProj A).chart U hU ⁻¹ᵁ V)))
    (b : (twistingSheaf (A.grading U) j).val.obj
      (op ((relativeProj A).chart U hU ⁻¹ᵁ V))) :
    (cmpNested A W U h hW hU (i + j)).app V hV
        (absoluteTwistProduct (A.grading U) i j ((relativeProj A).chart U hU ⁻¹ᵁ V) a b)
      = absoluteTwistProduct (A.grading W) i j ((relativeProj A).chart W hW ⁻¹ᵁ V)
          ((cmpNested A W U h hW hU i).app V hV a)
          ((cmpNested A W U h hW hU j).app V hV b) := by
  refine Eq.trans (cmpNested_app_val A W U h hW hU (i + j) V hV _) ?_
  refine Eq.trans (chartLeg_restrictTwistIso_mul A W U h hW hU i j
    (chart_preimage_eq A W U h hW hU V)
    (homOfLE (image_preimage_le_preimage A W U h hW hU V)) a b) ?_
  exact congrArg₂ (absoluteTwistProduct (A.grading W) i j
      ((relativeProj A).chart W hW ⁻¹ᵁ V))
    (cmpNested_app_val A W U h hW hU i V hV a).symm
    (cmpNested_app_val A W U h hW hU j V hV b).symm

/-- For affine opens `W ⊆ U`, the isomorphism of the twists over the inverse image of `W` respects
the unit section. -/
theorem cmpNested_one (V : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W) :
    (cmpNested A W U h hW hU 0).app V hV
        (absoluteTwistUnit (A.grading U) ((relativeProj A).chart U hU ⁻¹ᵁ V))
      = absoluteTwistUnit (A.grading W) ((relativeProj A).chart W hW ⁻¹ᵁ V) :=
  (cmpNested_app_val A W U h hW hU 0 V hV _).trans
    (chartLeg_restrictTwistIso_one A W U h hW hU (chart_preimage_eq A W U h hW hU V)
      (homOfLE (image_preimage_le_preimage A W U h hW hU V)))

end Nested

/-! ### The isomorphism through a third affine open -/

section Meet

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (W U : S.Opens) (hW : IsAffineOpen W)
  (hU : IsAffineOpen U)

/-- The isomorphism of the twists of `Proj A(U)` and `Proj A(W)` through an affine open below `U`
and `W` respects products. -/
theorem meetLoc_mul (i j : ℤ) (m : meetIndex W U)
    (V : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ (m.1.1 : S.Opens))
    (a : (twistingSheaf (A.grading U) i).val.obj
      (op ((relativeProj A).chart U hU ⁻¹ᵁ V)))
    (b : (twistingSheaf (A.grading U) j).val.obj
      (op ((relativeProj A).chart U hU ⁻¹ᵁ V))) :
    (meetLoc A W U hW hU (i + j) m).app V hV
        (absoluteTwistProduct (A.grading U) i j ((relativeProj A).chart U hU ⁻¹ᵁ V) a b)
      = absoluteTwistProduct (A.grading W) i j ((relativeProj A).chart W hW ⁻¹ᵁ V)
          ((meetLoc A W U hW hU i m).app V hV a)
          ((meetLoc A W U hW hU j m).app V hV b) :=
  isMul_of_model hV
    (meetLoc A W U hW hU i m) (meetLoc A W U hW hU j m) (meetLoc A W U hW hU (i + j) m)
    (cmpNested A (m.1.1 : S.Opens) W (m.2.trans inf_le_left) m.1.2 hW i)
    (cmpNested A (m.1.1 : S.Opens) W (m.2.trans inf_le_left) m.1.2 hW j)
    (cmpNested A (m.1.1 : S.Opens) W (m.2.trans inf_le_left) m.1.2 hW (i + j))
    (cmpNested A (m.1.1 : S.Opens) U (m.2.trans inf_le_right) m.1.2 hU i)
    (cmpNested A (m.1.1 : S.Opens) U (m.2.trans inf_le_right) m.1.2 hU j)
    (cmpNested A (m.1.1 : S.Opens) U (m.2.trans inf_le_right) m.1.2 hU (i + j))
    (absoluteTwistProduct (A.grading U) i j ((relativeProj A).chart U hU ⁻¹ᵁ V))
    (absoluteTwistProduct (A.grading W) i j ((relativeProj A).chart W hW ⁻¹ᵁ V))
    (absoluteTwistProduct (A.grading (m.1.1 : S.Opens)) i j
      ((relativeProj A).chart (m.1.1 : S.Opens) m.1.2 ⁻¹ᵁ V))
    (isComposite_meetLoc A W U hW hU i m (m.2.trans inf_le_left) (m.2.trans inf_le_right) V hV)
    (isComposite_meetLoc A W U hW hU j m (m.2.trans inf_le_left) (m.2.trans inf_le_right) V hV)
    (isComposite_meetLoc A W U hW hU (i + j) m (m.2.trans inf_le_left)
      (m.2.trans inf_le_right) V hV)
    (cmpNested_mul A (m.1.1 : S.Opens) U (m.2.trans inf_le_right) m.1.2 hU i j V hV)
    (cmpNested_mul A (m.1.1 : S.Opens) W (m.2.trans inf_le_left) m.1.2 hW i j V hV) a b

/-- The isomorphism of the twists of `Proj A(U)` and `Proj A(W)` through an affine open below `U`
and `W` respects the unit section. -/
theorem meetLoc_one (m : meetIndex W U) (V : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ (m.1.1 : S.Opens)) :
    (meetLoc A W U hW hU 0 m).app V hV
        (absoluteTwistUnit (A.grading U) ((relativeProj A).chart U hU ⁻¹ᵁ V))
      = absoluteTwistUnit (A.grading W) ((relativeProj A).chart W hW ⁻¹ᵁ V) :=
  isOne_of_model hV (meetLoc A W U hW hU 0 m)
    (cmpNested A (m.1.1 : S.Opens) W (m.2.trans inf_le_left) m.1.2 hW 0)
    (cmpNested A (m.1.1 : S.Opens) U (m.2.trans inf_le_right) m.1.2 hU 0)
    (absoluteTwistUnit (A.grading U) ((relativeProj A).chart U hU ⁻¹ᵁ V))
    (absoluteTwistUnit (A.grading W) ((relativeProj A).chart W hW ⁻¹ᵁ V))
    (absoluteTwistUnit (A.grading (m.1.1 : S.Opens))
      ((relativeProj A).chart (m.1.1 : S.Opens) m.1.2 ⁻¹ᵁ V))
    (isComposite_meetLoc A W U hW hU 0 m (m.2.trans inf_le_left) (m.2.trans inf_le_right) V hV)
    (cmpNested_one A (m.1.1 : S.Opens) U (m.2.trans inf_le_right) m.1.2 hU V hV)
    (cmpNested_one A (m.1.1 : S.Opens) W (m.2.trans inf_le_left) m.1.2 hW V hV)

end Meet

/-! ### Two arbitrary affine opens -/

section Glue

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (W U : S.Opens) (hW : IsAffineOpen W)
  (hU : IsAffineOpen U)
  (hpre : (relativeProj A).toBase ⁻¹ᵁ W ≤ (relativeProj A).toBase ⁻¹ᵁ U)

/-- Over the inverse image of an affine open below `W` and `U`, the isomorphism of the twists is the
one through this affine open. -/
theorem resLE_cmpGen_eq_meetLoc (n : ℤ)
    (p : S.affineOpens) (hpW : (p.1 : S.Opens) ≤ W) (hpU : (p.1 : S.Opens) ≤ U)
    (V V₀ : (relativeProj A).scheme.Opens) (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W)
    (hV₀ : V₀ ≤ V) (hV₀p : V₀ ≤ (relativeProj A).toBase ⁻¹ᵁ (p.1 : S.Opens))
    (t : (twistingSheaf (A.grading U) n).val.obj
      (op ((relativeProj A).chart U hU ⁻¹ᵁ V))) :
    (pushforwardVal ((relativeProj A).chart W hW) (twistingSheaf (A.grading W) n)).resLE hV₀
        ((cmpGen A W U hW hU n hpre).app V hV t)
      = (meetLoc A W U hW hU n ⟨p, le_inf hpW hpU⟩).app V₀ hV₀p
          ((pushforwardVal ((relativeProj A).chart U hU)
            (twistingSheaf (A.grading U) n)).resLE hV₀ t) := by
  refine Eq.trans ((cmpGen A W U hW hU n hpre).naturality hV hV₀ t).symm ?_
  exact cmpGen_agreeOn_meetLoc A W U hW hU n hpre p hpW hpU V₀ (hV₀.trans hV) hV₀p _

/-- Over the inverse image of an affine open below `W` and `U`, the isomorphism of the twists
respects products. -/
theorem resLE_cmpGen_mul (i j : ℤ) (p : S.affineOpens) (hpW : (p.1 : S.Opens) ≤ W)
    (hpU : (p.1 : S.Opens) ≤ U) (V V₀ : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W) (hV₀ : V₀ ≤ V)
    (hV₀p : V₀ ≤ (relativeProj A).toBase ⁻¹ᵁ (p.1 : S.Opens))
    (a : (twistingSheaf (A.grading U) i).val.obj
      (op ((relativeProj A).chart U hU ⁻¹ᵁ V)))
    (b : (twistingSheaf (A.grading U) j).val.obj
      (op ((relativeProj A).chart U hU ⁻¹ᵁ V))) :
    (pushforwardVal ((relativeProj A).chart W hW)
          (twistingSheaf (A.grading W) (i + j))).resLE hV₀
        ((cmpGen A W U hW hU (i + j) hpre).app V hV
          (absoluteTwistProduct (A.grading U) i j ((relativeProj A).chart U hU ⁻¹ᵁ V) a b))
      = (pushforwardVal ((relativeProj A).chart W hW)
          (twistingSheaf (A.grading W) (i + j))).resLE hV₀
          (absoluteTwistProduct (A.grading W) i j ((relativeProj A).chart W hW ⁻¹ᵁ V)
            ((cmpGen A W U hW hU i hpre).app V hV a)
            ((cmpGen A W U hW hU j hpre).app V hV b)) := by
  have h₀ := resLE_cmpGen_eq_meetLoc A W U hW hU hpre (i + j) p hpW hpU V V₀ hV hV₀ hV₀p
    (absoluteTwistProduct (A.grading U) i j ((relativeProj A).chart U hU ⁻¹ᵁ V) a b)
  have hₐ := resLE_cmpGen_eq_meetLoc A W U hW hU hpre i p hpW hpU V V₀ hV hV₀ hV₀p a
  have h_b := resLE_cmpGen_eq_meetLoc A W U hW hU hpre j p hpW hpU V V₀ hV hV₀ hV₀p b
  have hprodU := push_resLE_product (A.grading U) ((relativeProj A).chart U hU) i j hV₀ a b
  have hprodW := push_resLE_product (A.grading W) ((relativeProj A).chart W hW) i j hV₀
    ((cmpGen A W U hW hU i hpre).app V hV a)
    ((cmpGen A W U hW hU j hpre).app V hV b)
  have hmeet := meetLoc_mul A W U hW hU i j ⟨p, le_inf hpW hpU⟩ V₀ hV₀p
    ((pushforwardVal ((relativeProj A).chart U hU) (twistingSheaf (A.grading U) i)).resLE hV₀ a)
    ((pushforwardVal ((relativeProj A).chart U hU) (twistingSheaf (A.grading U) j)).resLE hV₀ b)
  refine h₀.trans ?_
  refine Eq.trans (congrArg
    (fun z ↦ (meetLoc A W U hW hU (i + j) ⟨p, le_inf hpW hpU⟩).app V₀ hV₀p z) hprodU) ?_
  refine hmeet.trans ?_
  refine Eq.trans ?_ hprodW.symm
  exact congrArg₂ (absoluteTwistProduct (A.grading W) i j
      ((relativeProj A).chart W hW ⁻¹ᵁ V₀)) hₐ.symm h_b.symm

/-- Two sections of the direct image of `𝒪(n)` are equal if they are equal over the inverse images
of the affine opens below `W` and `U`. -/
private theorem eq_of_resLE_eq (n : ℤ) (V : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W) (hVU : V ≤ (relativeProj A).toBase ⁻¹ᵁ U)
    (x y : (pushforwardVal ((relativeProj A).chart W hW) (twistingSheaf (A.grading W) n)).obj
      (op V))
    (h : ∀ r : {r : S.affineOpens // (r.1 : S.Opens) ≤ W ⊓ U},
      (pushforwardVal ((relativeProj A).chart W hW) (twistingSheaf (A.grading W) n)).resLE
          (inf_le_left : V ⊓ (relativeProj A).toBase ⁻¹ᵁ (r.1.1 : S.Opens) ≤ V) x
        = (pushforwardVal ((relativeProj A).chart W hW) (twistingSheaf (A.grading W) n)).resLE
          (inf_le_left : V ⊓ (relativeProj A).toBase ⁻¹ᵁ (r.1.1 : S.Opens) ≤ V) y) :
    x = y :=
  TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf (isSheaf_pushChart A W hW n)
    (fun r : {r : S.affineOpens // (r.1 : S.Opens) ≤ W ⊓ U} ↦
      V ⊓ (relativeProj A).toBase ⁻¹ᵁ (r.1.1 : S.Opens)) (fun _ ↦ inf_le_left)
    (TopCat.Sheaf.le_iSup_inf_of_le (le_iSup_preimage_inf A W U V hV hVU)) h

/-- The isomorphism of the twists of `Proj A(U)` and `Proj A(W)` respects products. -/
theorem cmpGen_mul (i j : ℤ) (V : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W)
    (a : (twistingSheaf (A.grading U) i).val.obj
      (op ((relativeProj A).chart U hU ⁻¹ᵁ V)))
    (b : (twistingSheaf (A.grading U) j).val.obj
      (op ((relativeProj A).chart U hU ⁻¹ᵁ V))) :
    (cmpGen A W U hW hU (i + j) hpre).app V hV
        (absoluteTwistProduct (A.grading U) i j ((relativeProj A).chart U hU ⁻¹ᵁ V) a b)
      = absoluteTwistProduct (A.grading W) i j ((relativeProj A).chart W hW ⁻¹ᵁ V)
          ((cmpGen A W U hW hU i hpre).app V hV a)
          ((cmpGen A W U hW hU j hpre).app V hV b) :=
  eq_of_resLE_eq A W U hW (i + j) V hV (hV.trans hpre) _ _ fun r ↦
    resLE_cmpGen_mul A W U hW hU hpre i j r.1
      (r.2.trans (inf_le_left : W ⊓ U ≤ W)) (r.2.trans (inf_le_right : W ⊓ U ≤ U)) V
      (V ⊓ (relativeProj A).toBase ⁻¹ᵁ (r.1.1 : S.Opens)) hV inf_le_left inf_le_right a b

/-- Over the inverse image of an affine open below `W` and `U`, the isomorphism of the twists
respects the unit section. -/
theorem resLE_cmpGen_one (p : S.affineOpens) (hpW : (p.1 : S.Opens) ≤ W) (hpU : (p.1 : S.Opens) ≤ U)
    (V V₀ : (relativeProj A).scheme.Opens) (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W)
    (hV₀ : V₀ ≤ V) (hV₀p : V₀ ≤ (relativeProj A).toBase ⁻¹ᵁ (p.1 : S.Opens)) :
    (pushforwardVal ((relativeProj A).chart W hW) (twistingSheaf (A.grading W) 0)).resLE hV₀
        ((cmpGen A W U hW hU 0 hpre).app V hV
          (absoluteTwistUnit (A.grading U) ((relativeProj A).chart U hU ⁻¹ᵁ V)))
      = (pushforwardVal ((relativeProj A).chart W hW)
          (twistingSheaf (A.grading W) 0)).resLE hV₀
          (absoluteTwistUnit (A.grading W) ((relativeProj A).chart W hW ⁻¹ᵁ V)) := by
  have h₀ := resLE_cmpGen_eq_meetLoc A W U hW hU hpre 0 p hpW hpU V V₀ hV hV₀ hV₀p
    (absoluteTwistUnit (A.grading U) ((relativeProj A).chart U hU ⁻¹ᵁ V))
  have hunitU := push_resLE_unit (A.grading U) ((relativeProj A).chart U hU) hV₀
  have hunitW := push_resLE_unit (A.grading W) ((relativeProj A).chart W hW) hV₀
  have hmeet := meetLoc_one A W U hW hU ⟨p, le_inf hpW hpU⟩ V₀ hV₀p
  refine h₀.trans ?_
  refine Eq.trans (congrArg
    (fun z ↦ (meetLoc A W U hW hU 0 ⟨p, le_inf hpW hpU⟩).app V₀ hV₀p z) hunitU) ?_
  exact hmeet.trans hunitW.symm

/-- The isomorphism of the twists of `Proj A(U)` and `Proj A(W)` respects the unit section. -/
theorem cmpGen_one (V : (relativeProj A).scheme.Opens) (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W) :
    (cmpGen A W U hW hU 0 hpre).app V hV
        (absoluteTwistUnit (A.grading U) ((relativeProj A).chart U hU ⁻¹ᵁ V))
      = absoluteTwistUnit (A.grading W) ((relativeProj A).chart W hW ⁻¹ᵁ V) :=
  eq_of_resLE_eq A W U hW 0 V hV (hV.trans hpre) _ _ fun r ↦
    resLE_cmpGen_one A W U hW hU hpre r.1
      (r.2.trans (inf_le_left : W ⊓ U ≤ W)) (r.2.trans (inf_le_right : W ⊓ U ≤ U)) V
      (V ⊓ (relativeProj A).toBase ⁻¹ᵁ (r.1.1 : S.Opens)) hV inf_le_left inf_le_right

end Glue

end DCAG.AlgebraicGeometry.TwistGluedProduct

end
