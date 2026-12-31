/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/ClosedImmersionFinitePresentationLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnFlatness.SubschemeFiltered

/-!
# A closed subscheme as the limit of its finite-presentation enlargements

Let `K` be a quasi-coherent ideal sheaf on a scheme `Y` which is the supremum of the ideal sheaves
`J ≤ K` whose closed subscheme is of finite presentation over `Y`. Then the closed subscheme of `K`
is the limit of those of the `J`.

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.IsSupOfFinitePresentation`: the condition on `K`.
* `AlgebraicGeometry.finitePresentationCone`: the cone over the system of enlargements.
* `AlgebraicGeometry.isLimitFinitePresentationCone`: the limit in `Over Y`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DCAG.Flatness

universe u

namespace AlgebraicGeometry

/-- Two morphisms of `Over Y` with the same source and with target an object whose structure
morphism is a monomorphism are equal. -/
theorem subsingleton_over_hom_of_mono {Y Z : Scheme.{u}} (g : Z ⟶ Y) [Mono g] (A : Over Y) :
    Subsingleton (A ⟶ Over.mk g) :=
  ⟨fun p q ↦ Over.OverMorphism.ext (by
    rw [← cancel_mono g]; exact (Over.w p).trans (Over.w q).symm)⟩

/-- A quasi-coherent sheaf of ideals is the supremum of the sheaves of ideals below it which cut out
closed subschemes of finite presentation. -/
abbrev Scheme.IdealSheafData.IsSupOfFinitePresentation {Y : Scheme.{u}}
    (K : Y.IdealSheafData) : Prop :=
  (⨆ J : FinitePresentationSubscheme K, J.1) = K

variable {Y Z : Scheme.{u}} {K : Y.IdealSheafData}

/-- The supremum of the ideal sheaves of the finite-presentation enlargements of a closed subscheme
is below its ideal sheaf. -/
theorem iSup_le_of_finitePresentationSubscheme (K : Y.IdealSheafData) :
    (⨆ J : FinitePresentationSubscheme K, J.1) ≤ K :=
  iSup_le fun J ↦ J.2.2

/-- `IsSupOfFinitePresentation` holds if every section of `K` over an affine open lies in a finitely
generated ideal sheaf below `K`. -/
theorem isSupOfFinitePresentation_of_forall_mem (K : Y.IdealSheafData)
    (h : ∀ (U : Y.affineOpens) (x : Γ(Y, U.1)), x ∈ K.ideal U →
      ∃ J : Y.IdealSheafData, FinitePresentation J.subschemeι ∧ J ≤ K ∧ x ∈ J.ideal U) :
    K.IsSupOfFinitePresentation := by
  refine le_antisymm (iSup_le_of_finitePresentationSubscheme K)
    (Scheme.IdealSheafData.le_of_iSup_eq_top (fun U : Y.affineOpens ↦ U)
      (iSup_affineOpens_eq_top Y) fun U x hx ↦ ?_)
  obtain ⟨J, hJfp, hJle, hJmem⟩ := h U x hx
  rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply]
  exact Submodule.mem_iSup_of_mem ⟨J, hJfp, hJle⟩ hJmem

/-- The index category of the inverse system of finite-presentation enlargements is cofiltered. -/
theorem isCofiltered_finitePresentationSubscheme_op (K : Y.IdealSheafData) :
    IsCofiltered (FinitePresentationSubscheme K)ᵒᵖ :=
  have := finitePresentationSubscheme_isFiltered K
  inferInstance

/-- Each stage of the inverse system is a closed immersion into `Y` of finite presentation. -/
theorem finitePresentation_subschemeDiagram_obj (K : Y.IdealSheafData)
    (J : (FinitePresentationSubscheme K)ᵒᵖ) :
    FinitePresentation ((subschemeDiagram K).obj J).hom :=
  J.unop.2.1

/-- Each stage of the inverse system is a closed immersion into `Y`. -/
instance isClosedImmersion_subschemeDiagram_obj (K : Y.IdealSheafData)
    (J : (FinitePresentationSubscheme K)ᵒᵖ) :
    IsClosedImmersion ((subschemeDiagram K).obj J).hom :=
  inferInstanceAs (IsClosedImmersion (J.unop.1).subschemeι)

/-- The transition morphisms of the inverse system are closed immersions. -/
theorem isClosedImmersion_subschemeDiagram_map (K : Y.IdealSheafData)
    {J H : (FinitePresentationSubscheme K)ᵒᵖ} (p : J ⟶ H) :
    IsClosedImmersion ((subschemeDiagram K).map p).left := by
  have hcomp : ((subschemeDiagram K).map p).left ≫ ((subschemeDiagram K).obj H).hom =
      ((subschemeDiagram K).obj J).hom := Over.w ((subschemeDiagram K).map p)
  have : IsClosedImmersion (((subschemeDiagram K).map p).left ≫
      ((subschemeDiagram K).obj H).hom) := hcomp ▸ inferInstance
  exact IsClosedImmersion.of_comp_isClosedImmersion _ ((subschemeDiagram K).obj H).hom

/-- The canonical map from a closed subscheme to one of its finite-presentation enlargements. -/
def toFinitePresentationStage (g : Z ⟶ Y) [IsClosedImmersion g] (hg : K ≤ g.ker)
    (J : FinitePresentationSubscheme K) : Z ⟶ J.1.subscheme :=
  IsClosedImmersion.lift J.1.subschemeι g
    ((Scheme.IdealSheafData.ker_subschemeι J.1).le.trans (J.2.2.trans hg))

/-- The map `toFinitePresentationStage g hg J` composed with the closed immersion of the stage `J`
into `Y` is `g`. -/
@[simp]
theorem toFinitePresentationStage_fac (g : Z ⟶ Y) [IsClosedImmersion g] (hg : K ≤ g.ker)
    (J : FinitePresentationSubscheme K) :
    toFinitePresentationStage g hg J ≫ J.1.subschemeι = g :=
  IsClosedImmersion.lift_fac _ _ _

/-- The leg of `AlgebraicGeometry.finitePresentationCone` at one stage. -/
def finitePresentationConeLeg (g : Z ⟶ Y) [IsClosedImmersion g] (hg : K ≤ g.ker)
    (J : (FinitePresentationSubscheme K)ᵒᵖ) :
    (Over.mk g : Over Y) ⟶ (subschemeDiagram K).obj J :=
  Over.homMk (toFinitePresentationStage g hg J.unop)
    (by simp [subschemeDiagram])

/-- The cone, with vertex a closed immersion whose ideal sheaf dominates `K`, on the inverse system
of finite-presentation closed subschemes above `K`. -/
def finitePresentationCone (g : Z ⟶ Y) [IsClosedImmersion g] (hg : K ≤ g.ker) :
    Cone (subschemeDiagram K) where
  pt := Over.mk g
  π :=
    { app := finitePresentationConeLeg g hg
      naturality := fun _ _ _ ↦ (subsingleton_over_hom_of_mono _ _).elim _ _ }

/-- Every stage of the inverse system dominates the ideal sheaf of the vertex of any cone. -/
theorem le_ker_cone_pt (c : Cone (subschemeDiagram K)) (J : FinitePresentationSubscheme K) :
    J.1 ≤ c.pt.hom.ker := by
  have hw : (c.π.app (Opposite.op J)).left ≫ J.1.subschemeι = c.pt.hom :=
    Over.w (c.π.app (Opposite.op J))
  have hker : J.1.subschemeι.ker = J.1 := Scheme.IdealSheafData.ker_subschemeι J.1
  have h : J.1.subschemeι.ker ≤ ((c.π.app (Opposite.op J)).left ≫ J.1.subschemeι).ker :=
    Scheme.Hom.le_ker_comp _ _
  rw [hker, hw] at h
  exact h

/-- The lift of an arbitrary cone to the vertex of `finitePresentationCone`. -/
def finitePresentationConeLift (g : Z ⟶ Y) [IsClosedImmersion g]
    (hK : K.IsSupOfFinitePresentation) (hgK : g.ker ≤ K)
    (c : Cone (subschemeDiagram K)) : c.pt.left ⟶ Z :=
  IsClosedImmersion.lift g c.pt.hom
    (hgK.trans (hK.ge.trans (iSup_le fun J ↦ le_ker_cone_pt c J)))

/-- The map `finitePresentationConeLift g hK hgK c` composed with `g` is the structure morphism of
the vertex of `c`. -/
@[simp]
theorem finitePresentationConeLift_fac (g : Z ⟶ Y) [IsClosedImmersion g]
    (hK : K.IsSupOfFinitePresentation) (hgK : g.ker ≤ K)
    (c : Cone (subschemeDiagram K)) :
    finitePresentationConeLift g hK hgK c ≫ g = c.pt.hom :=
  IsClosedImmersion.lift_fac _ _ _

/-- A closed subscheme of `Y` whose ideal sheaf satisfies `IsSupOfFinitePresentation` is the limit,
in `Over Y`, of the inverse system of finite-presentation closed subschemes of `Y` above it. -/
def isLimitFinitePresentationCone (g : Z ⟶ Y) [IsClosedImmersion g] (hg : K ≤ g.ker)
    (hgK : g.ker ≤ K) (hK : K.IsSupOfFinitePresentation) :
    IsLimit (finitePresentationCone g hg) where
  lift c := Over.homMk (finitePresentationConeLift g hK hgK c)
    (by simp [finitePresentationCone])
  fac _ _ := (subsingleton_over_hom_of_mono _ _).elim _ _
  uniq _ _ _ := (subsingleton_over_hom_of_mono _ _).elim _ _

/-- The source of a closed immersion `f` whose kernel satisfies `IsSupOfFinitePresentation` is the
limit of the finite-presentation closed subschemes of the target containing it. -/
def isLimitFinitePresentationConeKer {X : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]
    (hf : f.ker.IsSupOfFinitePresentation) :
    IsLimit (finitePresentationCone f (le_refl f.ker)) :=
  isLimitFinitePresentationCone f (le_refl f.ker) (le_refl f.ker) hf

end AlgebraicGeometry
