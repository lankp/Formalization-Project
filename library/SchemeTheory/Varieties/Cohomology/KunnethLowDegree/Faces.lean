/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/KunnethLowDegree/Faces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.KunnethLowDegree.FaceRetraction
public import SchemeTheory.CohomologyOfSchemes.KunnethLowDegree.LinearAlgebra
public import SchemeTheory.CohomologyOfSchemes.KunnethLowDegree.PointPushforward
public import SchemeTheory.Varieties.Cohomology.KunnethLowDegree.Bound

/-!
# The degree-one Künneth injectivity into the two faces

Let `X` and `Y` be proper and geometrically integral over an algebraically closed field `k`, with
rational points `x₀` and `y₀`, and let `W = X ×_k Y` with faces `i₁ : X ≅ X × {y₀} ⟶ W` and
`i₂ : Y ≅ {x₀} × Y ⟶ W`. Then the map

`H¹(W, 𝒪_W) ⟶ H¹(W, i₁_* i₁^* 𝒪_W) × H¹(W, i₂_* i₂^* 𝒪_W)`,

induced by the two units `𝒪_W ⟶ iⱼ_* iⱼ^* 𝒪_W`, is injective. It is used in the proof of
[Stacks, Tag 0BF3], where it follows from the Künneth formula [Stacks, Tag 0BED].

## Main definitions

The elided prefix is `DCAG.KunnethLowDegree`.

* `cohomologyOverFieldLinearMap`: a `Γ(S, 𝒪_S)`-linear map of first cohomology modules as a
  `k`-linear map.
* `cohomologyOverFieldEquivOfEq`: the cohomology over `k` for two equal structure morphisms.

## Main results

* `H1_unit_leray₁`: the composition of the edge morphism of a flat morphism with the restriction to
  a face.
* `injective_H1_faces`: the injectivity of the map to the cohomology of the two faces.

## References

* [Stacks Project, Tag 0BF3](https://stacks.math.columbia.edu/tag/0BF3)
* [Stacks Project, Tag 0BED](https://stacks.math.columbia.edu/tag/0BED)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace DCAG.KunnethLowDegree

variable {k : Type u} [Field k]

/-- Let `π : T ⟶ S` be a morphism of schemes over a field `k`. The `k`-linear map `H¹(S, F) → H¹(T,
G)` given by a map that is linear over `Γ(S, 𝒪_S)`, which acts on `H¹(T, G)` through `π`. -/
def cohomologyOverFieldLinearMap {T S : Scheme.{u}} (π : T ⟶ S) (p : S ⟶ Spec (.of k))
    (F : S.Modules) (G : T.Modules)
    (f : ((moduleGlobalSections S).rightDerived 1).obj F ⟶
      (ModuleCat.restrictScalars π.appTop.hom).obj
        (((moduleGlobalSections T).rightDerived 1).obj G)) :
    cohomologyOverField k p F 1 →ₗ[k] cohomologyOverField k (π ≫ p) G 1 where
  toFun := f.hom
  map_add' := f.hom.map_add
  map_smul' c x := by
    have := f.hom.map_smul (kOf p c)
      (show ((moduleGlobalSections S).rightDerived 1).obj F from x)
    change f.hom (((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom c •
        (show ((moduleGlobalSections S).rightDerived 1).obj F from x)) =
      (((Scheme.ΓSpecIso (.of k)).inv ≫ (π ≫ p).appLE ⊤ ⊤ (by simp)).hom c •
        (show ((moduleGlobalSections T).rightDerived 1).obj G from f.hom x))
    rw [kOf_eq p, kOf_eq (π ≫ p)]
    exact this

/-- The `k`-linear isomorphism between the cohomology modules of `F` over `k` with respect to two
equal structure morphisms `p = q`. -/
def cohomologyOverFieldEquivOfEq {T : Scheme.{u}} {p q : T ⟶ Spec (.of k)} (h : p = q)
    (F : T.Modules) (n : ℕ) :
    cohomologyOverField k p F n ≃ₗ[k] cohomologyOverField k q F n where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' c x := by subst h; rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Let `π : W ⟶ S` be flat, let `i : Z ⟶ W` be a morphism and let `c ∈ H¹(S, 𝒪_S)`. Map `c` to
`H¹(W, 𝒪_W)` by `𝒪_S ⟶ π_* 𝒪_W` and the edge morphism, and then to `H¹(W, i_* i^* 𝒪_W)` by the unit.
The result is the image under the edge morphism of the class that `faceSection π i` assigns to `c`.
-/
theorem H1_unit_leray₁ {W S Z : Scheme.{u}} (π : W ⟶ S) [Flat π] (i : Z ⟶ W)
    (c : ((moduleGlobalSections S).rightDerived 1).obj (SheafOfModules.unit S.ringCatSheaf)) :
    (((moduleGlobalSections W).rightDerived 1).map
        ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
          (SheafOfModules.unit W.ringCatSheaf))).hom
      ((leray₁ π (SheafOfModules.unit W.ringCatSheaf)).hom
        ((((moduleGlobalSections S).rightDerived 1).map
          (SheafOfModules.unitToPushforwardObjUnit π.toRingCatSheafHom)).hom c)) =
    (leray₁ π _).hom ((((moduleGlobalSections S).rightDerived 1).map (faceSection π i)).hom c) := by
  have hn := congrArg (fun g ↦ g.hom ((((moduleGlobalSections S).rightDerived 1).map
      (SheafOfModules.unitToPushforwardObjUnit π.toRingCatSheafHom)).hom c))
    (leray₁_naturality π ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
      (SheafOfModules.unit W.ringCatSheaf)))
  have hc : (((moduleGlobalSections S).rightDerived 1).map (faceSection π i)) =
      ((moduleGlobalSections S).rightDerived 1).map
          (SheafOfModules.unitToPushforwardObjUnit π.toRingCatSheafHom) ≫
        ((moduleGlobalSections S).rightDerived 1).map ((Scheme.Modules.pushforward π).map
          ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
            (SheafOfModules.unit W.ringCatSheaf))) :=
    ((moduleGlobalSections S).rightDerived 1).map_comp _ _
  rw [hc]
  exact hn.symm

/-- Let `π : W ⟶ S` be flat with a section `i : S ⟶ W`. Then the map `H¹(S, 𝒪_S) → H¹(W, 𝒪_W) →
H¹(W, i_* i^* 𝒪_W)` of the edge morphism and the unit is injective. -/
private theorem H1_unit_leray₁_injective {W S : Scheme.{u}} (π : W ⟶ S) [Flat π] (i : S ⟶ W)
    (h : i ≫ π = 𝟙 S)
    {a b : ((moduleGlobalSections S).rightDerived 1).obj (SheafOfModules.unit S.ringCatSheaf)}
    (hab : (((moduleGlobalSections W).rightDerived 1).map
        ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
          (SheafOfModules.unit W.ringCatSheaf))).hom
      ((leray₁ π (SheafOfModules.unit W.ringCatSheaf)).hom
        ((((moduleGlobalSections S).rightDerived 1).map
          (SheafOfModules.unitToPushforwardObjUnit π.toRingCatSheafHom)).hom a)) =
    (((moduleGlobalSections W).rightDerived 1).map
        ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
          (SheafOfModules.unit W.ringCatSheaf))).hom
      ((leray₁ π (SheafOfModules.unit W.ringCatSheaf)).hom
        ((((moduleGlobalSections S).rightDerived 1).map
          (SheafOfModules.unitToPushforwardObjUnit π.toRingCatSheafHom)).hom b))) :
    a = b := by
  have hm := (ModuleCat.mono_iff_injective _).mp (mono_leray₁ π
    ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj
      (SheafOfModules.unit W.ringCatSheaf))))
  rw [H1_unit_leray₁, H1_unit_leray₁] at hab
  exact injective_H_faceSection i π h 1 (hm hab)

/-- Let `π : W ⟶ S` be flat and `i : Z ⟶ W` a morphism with `H¹(S, π_* i_* i^* 𝒪_W) = 0`. Then the
map `H¹(S, 𝒪_S) → H¹(W, 𝒪_W) → H¹(W, i_* i^* 𝒪_W)` of the edge morphism and the unit is zero. -/
private theorem H1_unit_leray₁_eq_zero {W S Z : Scheme.{u}} (π : W ⟶ S) [Flat π] (i : Z ⟶ W)
    (hz : IsZero (((moduleGlobalSections S).rightDerived 1).obj
      ((Scheme.Modules.pushforward π).obj ((Scheme.Modules.pushforward i).obj
        ((Scheme.Modules.pullback i).obj (SheafOfModules.unit W.ringCatSheaf))))))
    (c : ((moduleGlobalSections S).rightDerived 1).obj (SheafOfModules.unit S.ringCatSheaf)) :
    (((moduleGlobalSections W).rightDerived 1).map
        ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
          (SheafOfModules.unit W.ringCatSheaf))).hom
      ((leray₁ π (SheafOfModules.unit W.ringCatSheaf)).hom
        ((((moduleGlobalSections S).rightDerived 1).map
          (SheafOfModules.unitToPushforwardObjUnit π.toRingCatSheafHom)).hom c)) = 0 := by
  rw [H1_unit_leray₁, (ModuleCat.isZero_iff_subsingleton.mp hz).elim
    ((((moduleGlobalSections S).rightDerived 1).map (faceSection π i)).hom c) 0]
  exact map_zero _

/-- The pullback `H¹(S, 𝒪_S) ⟶ H¹(W, 𝒪_W)` along a flat morphism `π : W ⟶ S`, as a `k`-linear
map. -/
private def pullbackH1 {W S : Scheme.{u}} (π : W ⟶ S) [Flat π] (p : S ⟶ Spec (.of k)) :
    cohomologyOverField k p (SheafOfModules.unit S.ringCatSheaf) 1 →ₗ[k]
      cohomologyOverField k (π ≫ p) (SheafOfModules.unit W.ringCatSheaf) 1 :=
  cohomologyOverFieldLinearMap π p _ _
    (((moduleGlobalSections S).rightDerived 1).map
      (SheafOfModules.unitToPushforwardObjUnit π.toRingCatSheafHom) ≫ leray₁ π _)

/-- The map induced on `H¹(W, 𝒪_W)` by the unit `𝒪_W ⟶ i_* i^* 𝒪_W` of a morphism `i : Z ⟶ W`. -/
private def unitH1 {W Z : Scheme.{u}} (q : W ⟶ Spec (.of k)) (i : Z ⟶ W) :
    cohomologyOverField k q (SheafOfModules.unit W.ringCatSheaf) 1 →+
      ((moduleGlobalSections W).rightDerived 1).obj ((Scheme.Modules.pushforward i).obj
        ((Scheme.Modules.pullback i).obj (SheafOfModules.unit W.ringCatSheaf))) :=
  (((moduleGlobalSections W).rightDerived 1).map
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app _)).hom.toAddMonoidHom

/-- Let `X` and `Y` be proper and geometrically integral over an algebraically closed field `k`,
with rational points `x₀` and `y₀`, and let `W = X ×_k Y` with faces `i₁ = (𝟙, y₀) : X ⟶ W` and `i₂
= (x₀, 𝟙) : Y ⟶ W`. Then the map `H¹(W, 𝒪_W) → H¹(W, i₁_* i₁^* 𝒪_W) × H¹(W, i₂_* i₂^* 𝒪_W)` induced
by the two units is injective. -/
theorem injective_H1_faces (k : Type u) [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))
    [IsProper fX] [IsProper fY] [GeometricallyIntegral fX] [GeometricallyIntegral fY]
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ fX = 𝟙 _) (y₀ : Spec (.of k) ⟶ Y)
    (hy₀ : y₀ ≫ fY = 𝟙 _) :
    let W := pullback fX fY
    let i₁ : X ⟶ W := pullback.lift (𝟙 X) (fX ≫ y₀) (by simp [hy₀])
    let i₂ : Y ⟶ W := pullback.lift (fY ≫ x₀) (𝟙 Y) (by simp [hx₀])
    let η₁ := (Scheme.Modules.pullbackPushforwardAdjunction i₁).unit.app
      (SheafOfModules.unit W.ringCatSheaf)
    let η₂ := (Scheme.Modules.pullbackPushforwardAdjunction i₂).unit.app
      (SheafOfModules.unit W.ringCatSheaf)
    Function.Injective (fun c : ((moduleGlobalSections W).rightDerived 1).obj
        (SheafOfModules.unit W.ringCatSheaf) ↦
      ((((moduleGlobalSections W).rightDerived 1).map η₁).hom c,
       (((moduleGlobalSections W).rightDerived 1).map η₂).hom c)) := by
  intro W i₁ i₂ η₁ η₂
  have := flat_of_spec_field fX
  have := flat_of_spec_field fY
  let π₁ := pullback.fst fX fY
  let π₂ := pullback.snd fX fY
  have h₁ : i₁ ≫ π₁ = 𝟙 X := pullback.lift_fst _ _ _
  have h₂ : i₂ ≫ π₂ = 𝟙 Y := pullback.lift_snd _ _ _
  have h₂₁ : i₂ ≫ π₁ = fY ≫ x₀ := pullback.lift_fst _ _ _
  have h₁₂ : i₁ ≫ π₂ = fX ≫ y₀ := pullback.lift_snd _ _ _
  obtain ⟨hfin, hdim⟩ := finrank_H1_pullback_le fX fY
  have := forall_finiteDimensional_cohomologyOverField_unit k fX 1
  have := forall_finiteDimensional_cohomologyOverField_unit k fY 1
  refine injective_prod_of_finrank_le
    ((cohomologyOverFieldEquivOfEq pullback.condition _ 1).toLinearMap ∘ₗ pullbackH1 π₁ fX)
    (pullbackH1 π₂ fY) (unitH1 (π₂ ≫ fY) i₁) (unitH1 (π₂ ≫ fY) i₂)
    (fun _ _ hab ↦ H1_unit_leray₁_injective π₁ i₁ h₁ hab)
    (fun _ _ hab ↦ H1_unit_leray₁_injective π₂ i₂ h₂ hab) (fun b ↦ ?_) (fun a ↦ ?_) hdim
  · exact H1_unit_leray₁_eq_zero π₂ i₁
      (isZero_H_pushforward_pushforward_of_comp_eq y₀ i₁ π₂ fX h₁₂
        ((Scheme.Modules.pullback i₁).obj _) 1 one_pos) b
  · exact H1_unit_leray₁_eq_zero π₁ i₂
      (isZero_H_pushforward_pushforward_of_comp_eq x₀ i₂ π₁ fY h₂₁
        ((Scheme.Modules.pullback i₂).obj _) 1 one_pos) a

end DCAG.KunnethLowDegree
