/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/ProperImageSystemComparison.lean,
StacksFrontier/AlgebraicGeometry/Limits/GoodDiagramClosedImmersion.lean,
StacksFrontier/AlgebraicGeometry/Limits/ProperModelFromClosedImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.Limits.ProperImageSystem
public import SchemeTheory.LimitsOfSchemes.FlatImageSystem
public import SchemeTheory.LimitsOfSchemes.ImageSystemComparison

/-!
# Proper models from a closed immersion

Let `f : X ⟶ Y` factor as a closed immersion followed by the base change of a proper morphism to the
model of a good diagram for `Y`. Then good diagrams for `X` and `Y` have models related by a proper
morphism, and the morphisms of image systems attached to `f` are proper at late stages.

## Main definitions

* `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.ofIsClosedImmersion`: the good diagram of
  a closed subscheme with the same model.

## Main results

* `AlgebraicGeometry.LimitNoetherianSituation.eventually_isProper_morphismAt_of_isProper_model`: a
  proper morphism of models gives proper morphisms at late stages.
* `AlgebraicGeometry.LimitNoetherianSituation.exists_properModel_of_isClosedImmersion`: the proper
  model.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry

namespace LimitNoetherianSituation

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]

/-- A morphism of image systems attached to `f : X ⟶ Y` is proper at all late stages if `f` is
induced by a proper morphism between the models of two good diagrams. -/
theorem eventually_isProper_morphismAt_of_isProper_model [FinallySmall.{u} I]
    (D : LimitNoetherianSituation.{v, u} I)
    {X Y : Scheme.{u}} {pX : X ⟶ D.limitScheme} {pY : Y ⟶ D.limitScheme}
    (f : X ⟶ Y) (hf : f ≫ pY = pX)
    [QuasiSeparated pX] [LocallyOfFiniteType pX] [QuasiCompact pX]
    [QuasiSeparated pY] [LocallyOfFiniteType pY] [QuasiCompact pY]
    (GX : GoodDiagram D pX) (GY : GoodDiagram D pY)
    (i₀ : I) (hX : GX.index ≤ i₀) (hY : GY.index ≤ i₀)
    (F : MorphismAt D f GX GY i₀ hX hY)
    (GX' : GoodDiagram D pX) (GY' : GoodDiagram D pY)
    (hi : GX'.index = GY'.index) (m : GX'.W ⟶ GY'.W) [IsProper m]
    (hm : m ≫ GY'.modelMap = GX'.modelMap ≫ D.system.map (eqToHom (congrArg op hi)))
    (ht : GX'.toModel ≫ m = f ≫ GY'.toModel) :
    ∃ (i₃ : I) (_ : i₀ ≤ i₃),
      ∀ (j : Over (op i₀)), i₃ ≤ unop j.left → IsProper (F.maps.app j) := by
  obtain ⟨i₁, hx₁, hy₁, F', hF'⟩ :=
    exists_morphismAt_isProper_of_isProper_model D f hf GX' GY' hi m hm ht
  obtain ⟨iA, hA₁, hA₂, Φ₀, Φ₀', hΦ₀⟩ := exists_eventual_iso_imageSystem D pX GX GX'
  obtain ⟨iB, hB₁, hB₂, Θ₀, Θ₀', hΘ₀⟩ := exists_eventual_iso_imageSystem D pY GY GY'
  obtain ⟨a, ha₀, ha₁⟩ := exists_ge_ge i₀ i₁
  obtain ⟨b, hbA, hbB⟩ := exists_ge_ge iA iB
  obtain ⟨c, hca, hcb⟩ := exists_ge_ge a b
  have hc₀ : i₀ ≤ c := ha₀.trans hca
  have hAc : iA ≤ c := hbA.trans hcb
  have hBc : iB ≤ c := hbB.trans hcb
  let Φ := MorphismAt.restrict D (𝟙 X) GX GX' hAc Φ₀
  let Φ' := MorphismAt.restrict D (𝟙 X) GX' GX hAc Φ₀'
  let Θ := MorphismAt.restrict D (𝟙 Y) GY GY' hBc Θ₀
  let Θ' := MorphismAt.restrict D (𝟙 Y) GY' GY hBc Θ₀'
  let F'c := MorphismAt.restrict D f GX' GY' (ha₁.trans hca) F'
  obtain ⟨i₃, hc₃, hnat⟩ :=
    eventually_natural_imageSystem_comparison D f GX GX' GY GY' c (hA₁.trans hAc) (hA₂.trans hAc)
      (hB₁.trans hBc) (hB₂.trans hBc) Φ Θ (MorphismAt.restrict D f GX GY hc₀ F) F'c
  refine ⟨i₃, hc₀.trans hc₃, fun j hj ↦ ?_⟩
  let j' : Over (op c) := Over.mk ((homOfLE (hc₃.trans hj)).op)
  have : IsIso (Φ.maps.app j') := ⟨⟨Φ'.maps.app j', (hΦ₀ _).1, (hΦ₀ _).2⟩⟩
  have : IsIso (Θ.maps.app j') := ⟨⟨Θ'.maps.app j', (hΘ₀ _).1, (hΘ₀ _).2⟩⟩
  change IsProper ((MorphismAt.restrict D f GX GY hc₀ F).maps.app j')
  refine (MorphismProperty.cancel_right_of_respectsIso (P := @IsProper) _ (Θ.maps.app j')).mp ?_
  rw [hnat j' hj]
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsProper) _
    (F'c.maps.app j')).mpr (hF' _)

/-- A morphism of image systems attached to `f : X ⟶ Y` is proper at all late stages if there are
good diagrams over a common stage whose models are related by a proper morphism compatible with
`f`. -/
theorem eventually_isProper_morphismAt_of_exists_model [FinallySmall.{u} I]
    (D : LimitNoetherianSituation.{v, u} I)
    {X Y : Scheme.{u}} {pX : X ⟶ D.limitScheme} {pY : Y ⟶ D.limitScheme}
    (f : X ⟶ Y) (hf : f ≫ pY = pX)
    [QuasiSeparated pX] [LocallyOfFiniteType pX] [QuasiCompact pX]
    [QuasiSeparated pY] [LocallyOfFiniteType pY] [QuasiCompact pY]
    (GX : GoodDiagram D pX) (GY : GoodDiagram D pY)
    (i₀ : I) (hX : GX.index ≤ i₀) (hY : GY.index ≤ i₀)
    (F : MorphismAt D f GX GY i₀ hX hY)
    (hmodel : ∃ (GX' : GoodDiagram D pX) (GY' : GoodDiagram D pY)
      (hi : GX'.index = GY'.index) (m : GX'.W ⟶ GY'.W) (_ : IsProper m),
      m ≫ GY'.modelMap = GX'.modelMap ≫ D.system.map (eqToHom (congrArg op hi)) ∧
        GX'.toModel ≫ m = f ≫ GY'.toModel) :
    ∃ (i₃ : I) (_ : i₀ ≤ i₃),
      ∀ (j : Over (op i₀)), i₃ ≤ unop j.left → IsProper (F.maps.app j) := by
  obtain ⟨GX', GY', hi, m, _, hm, ht⟩ := hmodel
  exact eventually_isProper_morphismAt_of_isProper_model D f hf GX GY i₀ hX hY F GX' GY' hi m hm ht

end LimitNoetherianSituation

end AlgebraicGeometry

namespace AlgebraicGeometry

namespace LimitNoetherianSituation

namespace GoodDiagram

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
  {D : LimitNoetherianSituation.{v, u} I}

section ClosedImmersion

variable {X Z : Scheme.{u}} {pZ : Z ⟶ D.limitScheme} {pX : X ⟶ D.limitScheme}

/-- A good diagram for `pZ : Z ⟶ S` and a closed immersion `u : X ⟶ Z` over `S` give a good diagram
for `pX : X ⟶ S` with the same stage, model and model morphism. -/
noncomputable def ofIsClosedImmersion (GZ : GoodDiagram D pZ) {u : X ⟶ Z}
    [IsClosedImmersion u] (hu : u ≫ pZ = pX) : GoodDiagram D pX :=
  have hcomm : pX ≫ D.limitCone.π.app (op GZ.index) = (u ≫ GZ.toModel) ≫ GZ.modelMap := by
    rw [← hu, Category.assoc, GZ.commutes, Category.assoc]
  have hlift : pullback.lift pX (u ≫ GZ.toModel) hcomm = u ≫ GZ.induced := by
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
      exact hu.symm
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
  { index := GZ.index
    W := GZ.W
    modelMap := GZ.modelMap
    toModel := u ≫ GZ.toModel
    commutes := hcomm
    locallyOfFiniteType := GZ.locallyOfFiniteType
    quasiCompact := GZ.quasiCompact
    isClosedImmersion := by
      rw [hlift]
      have : IsClosedImmersion GZ.induced := GZ.isClosedImmersion
      infer_instance }

/-- The good diagram `GZ.ofIsClosedImmersion hu` has the same stage index as `GZ`. -/
@[simp]
lemma ofIsClosedImmersion_index (GZ : GoodDiagram D pZ) {u : X ⟶ Z} [IsClosedImmersion u]
    (hu : u ≫ pZ = pX) : (GZ.ofIsClosedImmersion hu).index = GZ.index := rfl

/-- The good diagram `GZ.ofIsClosedImmersion hu` has the same model as `GZ`. -/
@[simp]
lemma ofIsClosedImmersion_W (GZ : GoodDiagram D pZ) {u : X ⟶ Z} [IsClosedImmersion u]
    (hu : u ≫ pZ = pX) : (GZ.ofIsClosedImmersion hu).W = GZ.W := rfl

/-- The good diagram `GZ.ofIsClosedImmersion hu` has the same model morphism as `GZ`. -/
@[simp]
lemma ofIsClosedImmersion_modelMap (GZ : GoodDiagram D pZ) {u : X ⟶ Z} [IsClosedImmersion u]
    (hu : u ≫ pZ = pX) : (GZ.ofIsClosedImmersion hu).modelMap = GZ.modelMap := rfl

/-- The morphism of `GZ.ofIsClosedImmersion hu` into the model is `u ≫ GZ.toModel`. -/
@[simp]
lemma ofIsClosedImmersion_toModel (GZ : GoodDiagram D pZ) {u : X ⟶ Z} [IsClosedImmersion u]
    (hu : u ≫ pZ = pX) : (GZ.ofIsClosedImmersion hu).toModel = u ≫ GZ.toModel := rfl

end ClosedImmersion

end GoodDiagram

end LimitNoetherianSituation

end AlgebraicGeometry

namespace AlgebraicGeometry

namespace LimitNoetherianSituation

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]

/-- Suppose `X` is a closed subscheme of a scheme `X'` over `Y` which is the base change along
`H.toModel` of a proper morphism `Z.hom` of finite presentation, for a good diagram `H` for `Y`.
Then `X` and `Y` have good diagrams over one stage with models related by a proper morphism
compatible with `X ⟶ Y`. -/
theorem exists_properModel_of_isClosedImmersion
    (D : LimitNoetherianSituation.{v, u} I)
    {X Y X' : Scheme.{u}} {pX : X ⟶ D.limitScheme} {pY : Y ⟶ D.limitScheme}
    (f : X ⟶ Y) (hf : f ≫ pY = pX)
    (g : X' ⟶ Y) (ι : X ⟶ X') [IsClosedImmersion ι] (hιg : ι ≫ g = f)
    (H : GoodDiagram D pY) (Z : Over H.W) (hZ : FinitePresentation Z.hom) [IsProper Z.hom]
    (e : Over.mk g ≅ (Over.pullback H.toModel).obj Z) :
    ∃ (GX' : GoodDiagram D pX) (GY' : GoodDiagram D pY)
      (hi : GX'.index = GY'.index) (m : GX'.W ⟶ GY'.W) (_ : IsProper m),
      m ≫ GY'.modelMap = GX'.modelMap ≫ D.system.map (eqToHom (congrArg op hi)) ∧
        GX'.toModel ≫ m = f ≫ GY'.toModel := by
  have hu : ι ≫ (g ≫ pY) = pX := by rw [← Category.assoc, hιg, hf]
  have he : e.hom.left ≫ pullback.snd Z.hom H.toModel = g := e.hom.w
  have key : e.hom.left ≫ pullback.fst Z.hom H.toModel ≫ Z.hom = g ≫ H.toModel := by
    rw [pullback.condition, ← Category.assoc, he]
  refine ⟨(GoodDiagram.ofModel g rfl H Z hZ e).ofIsClosedImmersion hu, H, rfl, Z.hom,
    ‹IsProper Z.hom›, ?_, ?_⟩
  · change Z.hom ≫ H.modelMap = (Z.hom ≫ H.modelMap) ≫ D.system.map (eqToHom (congrArg op rfl))
    simp
  · change (ι ≫ e.hom.left ≫ pullback.fst Z.hom H.toModel) ≫ Z.hom = f ≫ H.toModel
    rw [← hιg]
    simp only [Category.assoc]
    rw [key]

/-- A morphism of image systems attached to `f` is proper at all late stages if `f` factors as a
closed immersion followed by the base change, along the map to the model of a good diagram for `Y`,
of a proper morphism of finite presentation. -/
theorem eventually_isProper_morphismAt_of_exists_properModel [FinallySmall.{u} I]
    (D : LimitNoetherianSituation.{v, u} I)
    {X Y : Scheme.{u}} {pX : X ⟶ D.limitScheme} {pY : Y ⟶ D.limitScheme}
    (f : X ⟶ Y) (hf : f ≫ pY = pX)
    [QuasiSeparated pX] [LocallyOfFiniteType pX] [QuasiCompact pX]
    [QuasiSeparated pY] [LocallyOfFiniteType pY] [QuasiCompact pY]
    (GX : GoodDiagram D pX) (GY : GoodDiagram D pY)
    (i₀ : I) (hX : GX.index ≤ i₀) (hY : GY.index ≤ i₀)
    (F : MorphismAt D f GX GY i₀ hX hY)
    (hfactor : ∃ (X' : Scheme.{u}) (g : X' ⟶ Y) (ι : X ⟶ X') (_ : IsClosedImmersion ι),
      ι ≫ g = f ∧ ∃ (H : GoodDiagram D pY) (Z : Over H.W) (_ : FinitePresentation Z.hom)
        (_ : IsProper Z.hom), Nonempty (Over.mk g ≅ (Over.pullback H.toModel).obj Z)) :
    ∃ (i₃ : I) (_ : i₀ ≤ i₃),
      ∀ (j : Over (op i₀)), i₃ ≤ unop j.left → IsProper (F.maps.app j) := by
  obtain ⟨X', g, ι, hι, hιg, H, Z, hZ, hprop, ⟨e⟩⟩ := hfactor
  have := hι
  have := hprop
  exact eventually_isProper_morphismAt_of_exists_model D f hf GX GY i₀ hX hY F
    (exists_properModel_of_isClosedImmersion D f hf g ι hιg H Z hZ e)

end LimitNoetherianSituation

end AlgebraicGeometry
