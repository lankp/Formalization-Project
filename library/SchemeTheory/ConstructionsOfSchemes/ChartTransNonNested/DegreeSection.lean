/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChartTransNonNested/DegreeSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwistRigidity.Pointwise
public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.PushforwardCocycle
public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.TwistSectionOn
public import SchemeTheory.ConstructionsOfSchemes.NestedCocycleReduction.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjInclusionDegreeSection.Basic

/-!
# The isomorphisms between the twists on the global sections of homogeneous elements

Let `A` be a quasi-coherent graded algebra over a scheme `S` and `W ⊆ U` affine opens. The morphism
from the direct image of `𝒪(k)` on `Proj A(U)` to that on `Proj A(W)` carries the section defined by
a homogeneous element `c ∈ A(U)` of degree `k` to the section defined by its restriction to `W`.

## Main definitions

* `resTop`: the restriction of a global section of a twist to an open.

## Main results

* `map_transpose_comp_val_app_map`: if `φ : p^* M ⟶ N` carries the pullback of a global section to
  `t`, the morphism of direct images defined by `φ` carries its restrictions to those of `t`.
* `map_restrictUnit_comp_tailIso`: the direct image of the restriction to an open followed by
  `tailIso` is the direct image of an adjoint followed by `g_* p_* N ≅ f_* N`.
* `pushNested_eq_transpose`: the morphism `pushNested` is the direct image of the adjoint of the
  isomorphism of the twists followed by the isomorphism of the direct images.
* `pushNested_degreeSection`: the morphism `pushNested` carries the section of a homogeneous element
  `c` to the section of the restriction of `c` to `W`, over every open.
* `cmpNested_resTop_degreeSection`: over an open which lies over `W`, the isomorphism `cmpNested`
  carries the section of a homogeneous element `c` to the section of the restriction of `c` to `W`.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.NestedCocycleReduction
  (map_map_eq_map map_eq_map pushforward_map_val_app)
open DCAG.AlgebraicGeometry.ProjInclusionDegreeSection
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.AlgebraicGeometry.PullbackUnit
open DCAG.AlgebraicGeometry.PushforwardCocycle
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj

namespace DCAG.AlgebraicGeometry.ChartTransRelativeProj

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local implicit_reducible]
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u w

/-! ### Restriction maps and direct images -/

/-- The isomorphism `g_* p_* M ≅ (p ≫ g)_* M` is the identity on sections. -/
theorem pushforwardComp_app_hom_val_app {X Y Z : Scheme.{u}} (p : X ⟶ Y) (g : Y ⟶ Z)
    (M : X.Modules) (V : Z.Opens)
    (x : ((Scheme.Modules.pushforward p ⋙ Scheme.Modules.pushforward g).obj M).val.obj (op V)) :
    (((Scheme.Modules.pushforwardComp p g).app M).hom).val.app (op V) x = x :=
  rfl

/-- The isomorphism `f_* M ≅ g_* M` for `f = g` is a restriction map on sections. -/
theorem pushforwardCongr_app_hom_val_app {X Y : Scheme.{u}} {f g : X ⟶ Y} (hf : f = g)
    (M : X.Modules) (V : Y.Opens) (y : M.val.obj (op (f ⁻¹ᵁ V))) :
    (((Scheme.Modules.pushforwardCongr hf).app M).hom).val.app (op V) y =
      M.val.map (eqToHom (congrArg (fun k : X ⟶ Y ↦ k ⁻¹ᵁ V) hf).symm).op y :=
  rfl

/-- The isomorphism `g_* p_* M ≅ f_* M` for `p ≫ g = f` is natural in `M`. -/
theorem pushforwardTail_naturality {X Y Z : Scheme.{u}} (p : X ⟶ Y) (g : Y ⟶ Z)
    {f : X ⟶ Z} (htr : p ≫ g = f) {M N : X.Modules} (ρ : M ⟶ N) :
    ((Scheme.Modules.pushforwardComp p g).hom.app M ≫
          (Scheme.Modules.pushforwardCongr htr).hom.app M) ≫
        (Scheme.Modules.pushforward f).map ρ =
      (Scheme.Modules.pushforward g).map ((Scheme.Modules.pushforward p).map ρ) ≫
        ((Scheme.Modules.pushforwardComp p g).hom.app N ≫
          (Scheme.Modules.pushforwardCongr htr).hom.app N) :=
  ((Scheme.Modules.pushforwardComp p g ≪≫
    Scheme.Modules.pushforwardCongr htr).hom.naturality ρ).symm

/-- The isomorphism `g_* p_* N ≅ f_* N` for `p ≫ g = f` carries the restriction of a section to its
restriction. -/
theorem pushforwardTail_hom_val_app_map {X Y Z : Scheme.{u}} (p : X ⟶ Y) (g : Y ⟶ Z)
    {f : X ⟶ Z} (htr : p ≫ g = f) (N : X.Modules) (V : Z.Opens) {T : X.Opens}
    (a : op T ⟶ op (p ⁻¹ᵁ (g ⁻¹ᵁ V))) (b : op T ⟶ op (f ⁻¹ᵁ V)) (t : N.val.obj (op T)) :
    (pushforwardCompCongr p g htr N).val.app (op V) (N.val.map a t) =
      N.val.map b t := by
  refine Eq.trans (comp_app_of _ _ V rfl) ?_
  refine Eq.trans (congrArg
    ((((Scheme.Modules.pushforwardCongr htr).app N).hom).val.app (op V))
    (pushforwardComp_app_hom_val_app p g N V (N.val.map a t))) ?_
  refine Eq.trans (pushforwardCongr_app_hom_val_app htr N V (N.val.map a t)) ?_
  exact map_map_eq_map N.val a _ b t

/-- For an open immersion `p`, the unit of the adjunction of restriction and direct image followed
by the isomorphism with `p^* M` and a morphism `τ` is the unit of the adjunction of pullback and
direct image followed by `τ`. -/
theorem restrictUnit_comp_map_comp {X Y : Scheme.{u}} (p : X ⟶ Y) [IsOpenImmersion p]
    (M : Y.Modules) {N : X.Modules} (τ : (Scheme.Modules.pullback p).obj M ⟶ N) :
    (Scheme.Modules.restrictAdjunction p).unit.app M ≫
        (Scheme.Modules.pushforward p).map
          ((Scheme.Modules.restrictFunctorIsoPullback p).hom.app M ≫ τ) =
      (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M ≫
        (Scheme.Modules.pushforward p).map τ := by
  rw [Functor.map_comp, ← Category.assoc,
    ProjTwistTheta.restrictUnit_comp_map_restrictFunctorIsoPullback p M]

/-- Let `p` be an open immersion with `p ≫ g = f`. The direct image of the unit of the adjunction of
restriction and direct image, followed by `tailIso` for the isomorphism of the restriction of `M`
with `N` defined by `e : p^* M ≅ N`, is the direct image of the adjoint of `e` followed by
`g_* p_* N ≅ f_* N`. -/
theorem map_restrictUnit_comp_tailIso {X Y Z : Scheme.{u}} (p : X ⟶ Y) [IsOpenImmersion p]
    (g : Y ⟶ Z) {f : X ⟶ Z} (htr : p ≫ g = f) (M : Y.Modules) {N : X.Modules}
    (e : (Scheme.Modules.pullback p).obj M ≅ N) :
    (Scheme.Modules.pushforward g).map ((Scheme.Modules.restrictAdjunction p).unit.app M) ≫
        (tailIso p g f htr ((Scheme.Modules.restrictFunctorIsoPullback p).app M ≪≫ e)).hom =
      (Scheme.Modules.pushforward g).map (transpose p M e.hom) ≫
        pushforwardCompCongr p g htr N := by
  simp only [tailIso, pushforwardCompCongr, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  rw [← Category.assoc ((Scheme.Modules.pushforwardComp p g).hom.app _),
    pushforwardTail_naturality p g htr, ← Category.assoc, ← Functor.map_comp]
  exact congrArg (fun ρ ↦ (Scheme.Modules.pushforward g).map ρ ≫ pushforwardCompCongr p g htr N)
    (restrictUnit_comp_map_comp p M e.hom)

/-- Let `p ≫ g = f` and let `φ : p^* M ⟶ N` carry the pullback of a global section `m` to `t`. The
morphism `g_* M ⟶ g_* p_* N ≅ f_* N` defined by `φ` carries the restrictions of `m` to those of `t`.
-/
theorem map_transpose_comp_val_app_map {X Y Z : Scheme.{u}} (p : X ⟶ Y) (g : Y ⟶ Z) {f : X ⟶ Z}
    (htr : p ≫ g = f) {M : Y.Modules} {N : X.Modules} (φ : (Scheme.Modules.pullback p).obj M ⟶ N)
    {m : M.val.obj (op ⊤)} {t : N.val.obj (op ⊤)}
    (hφ : φ.val.app (op ⊤) (pullbackSection p M m) = t) (V : Z.Opens) :
    ((Scheme.Modules.pushforward g).map (transpose p M φ) ≫
          pushforwardCompCongr p g htr N).val.app (op V)
        (M.val.map (homOfLE (le_top : g ⁻¹ᵁ V ≤ ⊤)).op m) =
      N.val.map (homOfLE (le_top : f ⁻¹ᵁ V ≤ ⊤)).op t := by
  refine Eq.trans (comp_app_of _ _ V (y := N.val.map
    (homOfLE (le_top : p ⁻¹ᵁ (g ⁻¹ᵁ V) ≤ ⊤)).op t) ?_) ?_
  · refine Eq.trans (pushforward_map_val_app g _ V _) ?_
    refine Eq.trans (PresheafOfModules.naturality_apply (transpose p M φ).val _ _) ?_
    exact congrArg (N.val.map _) hφ
  · exact pushforwardTail_hom_val_app_map p g htr N V _ _ t

/-- The restriction of a global section of a twist to an open. -/
abbrev resTop {R : Type u} {σ : Type w} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (m : ℤ) (T : Opens (ProjectiveSpectrum.top 𝒜))
    (t : (twistingSheaf 𝒜 m).val.obj (op ⊤)) : (twistingSheaf 𝒜 m).val.obj (op T) :=
  (twistingSheaf 𝒜 m).val.map (homOfLE (le_top : T ≤ ⊤)).op t

/-- Let `p : Proj ℬ ⟶ Proj 𝒜` and `p ≫ g = f`, and let `φ : p^* 𝒪(n) ⟶ 𝒪(n)` carry the pullback of a
global section `m` to `t`. The morphism `g_* 𝒪(n) ⟶ g_* p_* 𝒪(n) ≅ f_* 𝒪(n)` defined by `φ` carries
the restrictions of `m` to those of `t`. -/
theorem map_transpose_comp_val_app_resTop {R R' : Type u} {σ σ' : Type w} [CommRing R]
    [CommRing R'] [SetLike σ R] [AddSubgroupClass σ R] [SetLike σ' R'] [AddSubgroupClass σ' R']
    {𝒜 : ℕ → σ} {ℬ : ℕ → σ'} [GradedRing 𝒜] [GradedRing ℬ] {Z : Scheme.{u}}
    (p : AlgebraicGeometry.Proj ℬ ⟶ AlgebraicGeometry.Proj 𝒜) (g : AlgebraicGeometry.Proj 𝒜 ⟶ Z)
    {f : AlgebraicGeometry.Proj ℬ ⟶ Z} (htr : p ≫ g = f) {n : ℤ}
    (φ : (Scheme.Modules.pullback p).obj (twistingSheaf 𝒜 n) ⟶ twistingSheaf ℬ n)
    {m : (twistingSheaf 𝒜 n).val.obj (op ⊤)} {t : (twistingSheaf ℬ n).val.obj (op ⊤)}
    (hφ : φ.val.app (op ⊤) (pullbackSection p (twistingSheaf 𝒜 n) m) = t) (V : Z.Opens) :
    ((Scheme.Modules.pushforward g).map (transpose p (twistingSheaf 𝒜 n) φ) ≫
          pushforwardCompCongr p g htr (twistingSheaf ℬ n)).val.app (op V)
        (resTop 𝒜 n (g ⁻¹ᵁ V) m) = resTop ℬ n (f ⁻¹ᵁ V) t :=
  map_transpose_comp_val_app_map p g htr φ hφ V

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (W U : S.Opens) (h : W ≤ U)
  (hW : IsAffineOpen W) (hU : IsAffineOpen U)

/-! ### The direct images -/

/-- The morphism `pushNested` is the direct image of the adjoint of the isomorphism of the twists
followed by the isomorphism of the direct images. -/
theorem pushNested_eq_transpose (n : ℤ) :
    pushNested A W U h hW hU n =
      (Scheme.Modules.pushforward ((relativeProj A).chart U hU)).map
          (transpose (projInclusionMap A W U h hW hU) (twistingSheaf (A.grading U) n)
            (ProjInclusionTwist.projInclusionTwistIso A W U h hW hU n).hom) ≫
        pushforwardCompCongr (projInclusionMap A W U h hW hU) ((relativeProj A).chart U hU)
          (projInclusionMap_comp_chart A W U h hW hU) (twistingSheaf (A.grading W) n) :=
  map_restrictUnit_comp_tailIso _ _ _ _ _

/-! ### The global sections of homogeneous elements -/

/-- The morphism `pushNested` carries the section of a homogeneous element `c` to the section of the
restriction of `c` to `W`, over every open. -/
theorem pushNested_degreeSection (k : ℕ) (c : (A.grading U) k)
    (V : (relativeProj A).scheme.Opens) :
    (pushNested A W U h hW hU (k : ℤ)).val.app (op V)
        (resTop (A.grading U) (k : ℤ) ((relativeProj A).chart U hU ⁻¹ᵁ V)
          (degreeSection (A.grading U) k c)) =
      resTop (A.grading W) (k : ℤ) ((relativeProj A).chart W hW ⁻¹ᵁ V)
        (degreeSection (A.grading W) k ⟨A.res h c, (A.res h).map_mem c.2⟩) := by
  rw [pushNested_eq_transpose]
  refine map_transpose_comp_val_app_resTop _ _ _ _ ?_ V
  rw [ProjInclusionTwist.projInclusionTwistIso_hom]
  exact projInclusionTwistMap_degreeSection A W U h hW hU k c

/-- Over an open which lies over `W`, the isomorphism `cmpNested` carries the section of a
homogeneous element `c` to the section of the restriction of `c` to `W`. -/
theorem cmpNested_resTop_degreeSection (k : ℕ) (c : (A.grading U) k)
    (V : (relativeProj A).scheme.Opens) (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W) :
    (cmpNested A W U h hW hU (k : ℤ)).app V hV
        (resTop (A.grading U) (k : ℤ) ((relativeProj A).chart U hU ⁻¹ᵁ V)
          (degreeSection (A.grading U) k c)) =
      resTop (A.grading W) (k : ℤ) ((relativeProj A).chart W hW ⁻¹ᵁ V)
        (degreeSection (A.grading W) k ⟨A.res h c, (A.res h).map_mem c.2⟩) :=
  (cmpNested_app A W U h hW hU (k : ℤ) V hV _).trans
    (pushNested_degreeSection A W U h hW hU k c V)

end DCAG.AlgebraicGeometry.ChartTransRelativeProj

end
