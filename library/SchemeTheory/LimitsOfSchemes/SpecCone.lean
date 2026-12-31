/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitApproxClose/CompatibleFamily.lean,
StacksFrontier/AlgebraicGeometry/LimitApproxClose/SpecCone.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.LimitApproxFinish.StageLimits
public import SchemeTheory.LimitsOfSchemes.StageColimit

/-!
# Charting families and the spectrum of a colimit of subalgebras

A family of elements at the first stage of a diagram of rings is transported to all stages. With a
family of elements of a ring `B` over the colimit it gives a compatible family of the fibre
products. If `B` is the colimit of the distinguished subalgebras over the index of pairs, `Spec B`
is the inverse limit of their spectra.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG

/-! ### Compatible lifts from one stage below all others -/

section Transported

variable {K : Type u} [Preorder K] (F : K ⥤ CommRingCat.{u}) (k₀ : K) (hk₀ : ∀ k : K, k₀ ≤ k)
  {n : ℕ} (f₀ : Fin n → F.obj k₀)

/-- A family at one stage, transported to every stage above it. -/
def transportedFam (k : K) (l : Fin n) : F.obj k := F.map (homOfLE (hk₀ k)) (f₀ l)

/-- The transported family is compatible with the transition maps. -/
lemma map_transportedFam {k k' : K} (u : k ⟶ k') (l : Fin n) :
    F.map u (transportedFam F k₀ hk₀ f₀ k l) = transportedFam F k₀ hk₀ f₀ k' l := by
  rw [transportedFam, transportedFam, ← ConcreteCategory.comp_apply, ← F.map_comp,
    Subsingleton.elim (homOfLE (hk₀ k) ≫ u) (homOfLE (hk₀ k'))]

/-- The transported family has the same image in the colimit as the original one. -/
lemma app_transportedFam {R : CommRingCat.{u}} (τ : F ⟶ (Functor.const K).obj R) (k : K)
    (l : Fin n) : τ.app k (transportedFam F k₀ hk₀ f₀ k l) = τ.app k₀ (f₀ l) := by
  rw [transportedFam]
  exact FibreProduct.app_naturality F τ (homOfLE (hk₀ k)) (f₀ l)

end Transported

/-! ### The charting family of the fibre products -/

namespace FibreProduct

variable {K : Type u} [Category.{u} K] (F : K ⥤ CommRingCat.{u}) {R : CommRingCat.{u}}
  (τ : F ⟶ (Functor.const K).obj R) {B : CommRingCat.{u}} (s : B ⟶ R) {n : ℕ} (g : Fin n → B)
  (f : ∀ k : K, Fin n → F.obj k) (hf : ∀ (k : K) (l : Fin n), τ.app k (f k l) = s (g l))

/-- The family of the fibre products `B ×_R R_k` made of a family of `B` and lifts of its images to
the stages. -/
def famMk (k : K) (l : Fin n) : obj s (τ.app k) := mk s (τ.app k) (g l) (f k l) (hf k l).symm

/-- The first component of the charting family is the stage-independent element. -/
@[simp]
lemma fst_famMk (k : K) (l : Fin n) : fst s (τ.app k) (famMk F τ s g f hf k l) = g l := rfl

/-- The second component of the charting family is the lift at that stage. -/
@[simp]
lemma snd_famMk (k : K) (l : Fin n) : snd s (τ.app k) (famMk F τ s g f hf k l) = f k l := rfl

/-- The family `famMk` is compatible with the transition maps if the lifts are. -/
lemma diagramMap_famMk (hcomp : ∀ {k k' : K} (u : k ⟶ k') (l : Fin n), F.map u (f k l) = f k' l)
    {k k' : K} (u : k ⟶ k') (l : Fin n) :
    diagramMap F τ s u (famMk F τ s g f hf k l) = famMk F τ s g f hf k' l :=
  ext s (τ.app k') rfl (hcomp u l)

end FibreProduct

end DCAG

namespace DCAG.StageSubalgebra

variable {K : Type u} [Preorder K] {F : K ⥤ CommRingCat.{u}} {B : CommRingCat.{u}}
  (τ : F ⟶ (Functor.const K).obj B) (P : ∀ k : K, Subalgebra ℤ (F.obj k) → Prop)

/-- The cone from `Spec B` over the spectra of the distinguished subalgebras, with legs the spectra
of the legs of `DCAG.StageSubalgebra.ringCocone`. -/
noncomputable def specDiagramCone :
    (Functor.const (StageSubalgebra F P)ᵒᵈ).obj (Spec B) ⟶ specDiagram F P where
  app j := Spec.map ((ringCocone (P := P) τ).ι.app (OrderDual.ofDual j))
  naturality {j k} u := by
    refine (Category.id_comp _).trans ?_
    exact (congrArg Spec.map
      ((ringCocone (P := P) τ).w (homOfLE (leOfHom u)))).symm.trans
      (Spec.map_comp _ _)

/-- The leg of the cone at a distinguished subalgebra is the spectrum of the corresponding leg of
`DCAG.StageSubalgebra.ringCocone`. -/
@[simp]
lemma specDiagramCone_app (j : (StageSubalgebra F P)ᵒᵈ) :
    (specDiagramCone τ P).app j =
      Spec.map ((ringCocone (P := P) τ).ι.app (OrderDual.ofDual j)) := rfl

/-- If `ringCocone τ` is a colimit cocone, `Spec B` is the inverse limit of the spectra of the
distinguished subalgebras. -/
noncomputable def isLimitSpecDiagramCone (hc : IsColimit (ringCocone (P := P) τ)) :
    IsLimit (Cone.mk (Spec B) (specDiagramCone τ P)) :=
  IsLimit.ofIsoLimit
    ((isLimitSpecMapCone hc).whiskerEquivalence (orderDualEquivalence (StageSubalgebra F P)))
    (Cone.ext (Iso.refl _) fun _ ↦ (Category.id_comp _).symm)

end DCAG.StageSubalgebra
