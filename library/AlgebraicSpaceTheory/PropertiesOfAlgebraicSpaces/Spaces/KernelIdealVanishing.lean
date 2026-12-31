/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/KernelIdealVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismKernelIdeal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso

/-!
# Vanishing of the kernel of the structure map

Let $f : X → Y$ be a morphism of algebraic spaces and $U$ an étale chart of $Y$. A function on $U$
in the kernel of $𝒪_Y → f_*𝒪_X$ vanishes on each scheme over $U$ whose morphism to $Y$ factors
through $f$.

## Main results

* `AlgebraicGeometry.Space.exists_isPullback_etale_surjective_atlas`: a scheme over an algebraic
  space is covered by its fibre product with an atlas.
* `AlgebraicGeometry.Space.exists_etaleChart_isPullback_of_presheafEtale`: the fibre product of an
  étale chart of $Y$ with a scheme étale over $X$ is an étale chart of $X$.
* `AlgebraicGeometry.Space.kernelIdealSheaf_le_ker_of_lift`: the vanishing statement above.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03G3](https://stacks.math.columbia.edu/tag/03G3)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 025Y](https://stacks.math.columbia.edu/tag/025Y)
* [Stacks Project, Tag 02VW](https://stacks.math.columbia.edu/tag/02VW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The covering by an atlas -/

/-- For a scheme `a` over an algebraic space `Z`, there is an étale atlas `T` of `Z` such that the
projection $a ×_Z T → a$ is étale and surjective. -/
theorem exists_isPullback_etale_surjective_atlas (Z : AlgebraicSpaces B S hS)
    {a : BigFppfOver B S hS} (y : yoneda.obj a ⟶ Z.1) :
    ∃ (T P : BigFppfOver B S hS) (t : yoneda.obj T ⟶ Z.1) (p : P ⟶ a) (r : P ⟶ T),
      (MorphismProperty.inverseImage
          (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf t ∧
        IsPullback (yoneda.map r) (yoneda.map p) t y ∧
        Etale ((BigFppfOver.toScheme B S hS).map p) ∧
        Surjective ((BigFppfOver.toScheme B S hS).map p) := by
  obtain ⟨T, t, htSurj, htEtale⟩ := Z.property.exists_atlas
  exact ⟨T, htEtale.rep.pullback y, t, htEtale.rep.snd y, htEtale.rep.fst' y, htEtale,
    htEtale.rep.isPullback' y,
    htEtale.property y (htEtale.rep.fst y) (htEtale.rep.snd y) (htEtale.rep.isPullback y),
    htSurj.property y (htEtale.rep.fst y) (htEtale.rep.snd y) (htEtale.rep.isPullback y)⟩

/-! ### Pullback along injective maps -/

/-- If the pullback of functions along `m` is injective, the kernel of the pullback along `m ≫ n` is
contained in that along `n`. -/
theorem ker_comp_le_ker_of_injective {T₁ T₂ T₃ : BigFppfOver B S hS} (m : T₁ ⟶ T₂)
    (n : T₂ ⟶ T₃)
    (hm : Function.Injective (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map m).op).hom) :
    RingHom.ker (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (m ≫ n)).op).hom ≤
      RingHom.ker (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map n).op).hom := by
  intro b hb
  rw [RingHom.mem_ker, Functor.map_comp, op_comp, Functor.map_comp, CommRingCat.hom_comp,
    RingHom.coe_comp, Function.comp_apply] at hb
  exact RingHom.mem_ker.2 (hm (hb.trans (map_zero _).symm))

variable {X Y : AlgebraicSpaces B S hS}

/-! ### Étale charts of a fibre product -/

/-- Let `U` be an étale chart of $Y$ and let `T` be a scheme étale over $X$. The fibre product of
`U` and `T` over $Y$ is an étale chart of $X$. -/
theorem exists_etaleChart_isPullback_of_presheafEtale (f : X ⟶ Y)
    (U : SmallEtale B S hS Y.1) {T : BigFppfOver B S hS} (t : yoneda.obj T ⟶ X.1)
    (ht : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf t) :
    ∃ (W : SmallEtale B S hS X.1)
      (c : (SmallEtale.toOver B S hS X.1).obj W ⟶ T)
      (g : (SmallEtale.toOver B S hS X.1).obj W ⟶ (SmallEtale.toOver B S hS Y.1).obj U),
      W.1.hom ≫ f.hom = yoneda.map g ≫ U.1.hom ∧
        IsPullback (yoneda.map g) (yoneda.map c) U.1.hom (t ≫ f.hom) := by
  have hpb : IsPullback (yoneda.map (U.2.rep.fst' (t ≫ f.hom)))
      (yoneda.map (U.2.rep.snd (t ≫ f.hom))) U.1.hom (t ≫ f.hom) :=
    U.2.rep.isPullback' (t ≫ f.hom)
  have hcEtale : Etale ((BigFppfOver.toScheme B S hS).map (U.2.rep.snd (t ≫ f.hom))) :=
    U.2.property (t ≫ f.hom) (U.2.rep.fst (t ≫ f.hom)) (U.2.rep.snd (t ≫ f.hom))
      (U.2.rep.isPullback (t ≫ f.hom))
  refine ⟨⟨CostructuredArrow.mk (yoneda.map (U.2.rep.snd (t ≫ f.hom)) ≫ t),
      etale_comp_of_scheme B S hS (U.2.rep.snd (t ≫ f.hom)) t hcEtale ht⟩,
    U.2.rep.snd (t ≫ f.hom), U.2.rep.fst' (t ≫ f.hom), ?_, hpb⟩
  change (yoneda.map (U.2.rep.snd (t ≫ f.hom)) ≫ t) ≫ f.hom =
    yoneda.map (U.2.rep.fst' (t ≫ f.hom)) ≫ U.1.hom
  rw [Category.assoc]
  exact hpb.w.symm

/-! ### The vanishing statement -/

/-- A function on an étale chart `U` of $Y$ in the kernel of $𝒪_Y → f_*𝒪_X$ vanishes on each étale
chart of $X$ with a morphism to `U` over `f`. -/
theorem kernelIdealSheaf_le_ker_of_chart (f : X ⟶ Y) (U : SmallEtale B S hS Y.1)
    (W : SmallEtale B S hS X.1)
    (g : (SmallEtale.toOver B S hS X.1).obj W ⟶ (SmallEtale.toOver B S hS Y.1).obj U)
    (hg : W.1.hom ≫ f.hom = yoneda.map g ≫ U.1.hom) :
    (kernelIdealSheaf B S hS f).obj (op U) ≤
      RingHom.ker (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map g).op).hom := by
  have e : chartBaseChangeMap B S hS f U (indexOfChartDiagram B S hS f ⟨W, U, g, hg⟩) = g :=
    chartBaseChangeMap_indexOfChartDiagram B S hS f ⟨W, U, g, hg⟩
  intro s hs
  rw [← e]
  exact (mem_ker_structureSharp_iff B S hS f U s).1 hs
    (indexOfChartDiagram B S hS f ⟨W, U, g, hg⟩)

/-- Let `k : a ⟶ U` be a morphism to an étale chart `U` of $Y$ whose composite with $U → Y$ factors
through `f`. A function on `U` in the kernel of $𝒪_Y → f_*𝒪_X$ vanishes on `a`. -/
theorem kernelIdealSheaf_le_ker_of_lift (f : X ⟶ Y) (U : SmallEtale B S hS Y.1)
    {a : BigFppfOver B S hS} (k : a ⟶ U.1.left) (y : yoneda.obj a ⟶ X.1)
    (hy : yoneda.map k ≫ U.1.hom = y ≫ f.hom) :
    (kernelIdealSheaf B S hS f).obj (op U) ≤
      RingHom.ker (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map k).op).hom := by
  obtain ⟨T, P, t, p, r, htEtale, hpbP, hpEtale, hpSurj⟩ :=
    exists_isPullback_etale_surjective_atlas B S hS X y
  obtain ⟨W, c, g, hcomm, hsqW⟩ :=
    exists_etaleChart_isPullback_of_presheafEtale B S hS f U t htEtale
  have hcone : yoneda.map (p ≫ k) ≫ U.1.hom = yoneda.map r ≫ t ≫ f.hom :=
    calc yoneda.map (p ≫ k) ≫ U.1.hom
        = yoneda.map p ≫ yoneda.map k ≫ U.1.hom := by
          rw [Functor.map_comp, Category.assoc]
      _ = (yoneda.map p ≫ y) ≫ f.hom := by rw [hy, Category.assoc]
      _ = (yoneda.map r ≫ t) ≫ f.hom := by rw [hpbP.w]
      _ = yoneda.map r ≫ t ≫ f.hom := Category.assoc _ _ _
  obtain ⟨w, hw⟩ : ∃ w : P ⟶ (SmallEtale.toOver B S hS X.1).obj W, w ≫ g = p ≫ k :=
    ⟨yoneda.preimage (hsqW.lift (yoneda.map (p ≫ k)) (yoneda.map r) hcone),
      yoneda.map_injective (by
        rw [Functor.map_comp, Functor.map_preimage]
        exact hsqW.lift_fst _ _ _)⟩
  have hinj : Function.Injective
      (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map p).op).hom := by
    rw [Scheme.Γ_map_op]
    exact Scheme.Hom.appTop_injective_of_flat_of_surjective _
  refine le_trans (kernelIdealSheaf_le_ker_of_chart B S hS f U W g hcomm) ?_
  refine le_trans (ker_le_ker_comp B S hS w g) ?_
  rw [hw]
  exact ker_comp_le_ker_of_injective B S hS p k hinj

end AlgebraicGeometry.Space

end
