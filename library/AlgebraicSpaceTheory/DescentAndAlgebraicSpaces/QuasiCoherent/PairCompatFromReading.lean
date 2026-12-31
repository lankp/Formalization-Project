/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/PairCompatFromReading.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.PairChartConnect

/-!
# Compatibility with transition isomorphisms on sections

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.transition_naturality_of_pairReading`: isomorphisms
  of the modules of a descent datum with the pullbacks of a module `M` commute with the transition
  isomorphisms if they do so on sections over the charts of the `Yᵢ ×_X Yⱼ`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

/-- Two morphisms of modules which agree on every chart are equal. -/
theorem hom_ext_of_val_app {A : AlgebraicSpaces B S hS}
    {M N : Modules.{u, u} B S hS A.1 A.2} {φ ψ : M ⟶ N}
    (h : ∀ U : SmallEtale B S hS A.1, φ.val.app (.op U) = ψ.val.app (.op U)) : φ = ψ :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun Uop ↦ h Uop.unop)

/-- The identification of the sections of a pullback along an étale morphism is injective. -/
theorem etaleSect_injective {A C : AlgebraicSpaces B S hS} (g : A ⟶ C)
    (hg : IsEtale B S hS g.hom) (M : Modules.{u, u} B S hS C.1 C.2)
    (U : SmallEtale B S hS A.1)
    {m m' : ((modulePullback B S hS g).obj M).val.obj (.op U)}
    (h : etaleSect B S hS g hg M U m = etaleSect B S hS g hg M U m') : m = m' :=
  ((etaleSectInv_etaleSect B S hS g hg M U m).symm.trans
      (congrArg (etaleSectInv B S hS g hg M U) h)).trans
    (etaleSectInv_etaleSect B S hS g hg M U m')

/-- The restriction along a morphism of equal charts over the identity is the identity. -/
theorem val_map_eq_eqToHom_of_hom_left_id {A : AlgebraicSpaces B S hS}
    (N : Modules.{u, u} B S hS A.1 A.2) {U V : SmallEtale B S hS A.1} (E : U = V)
    (k : V ⟶ U) (hk : HEq k.hom.left (𝟙 U.1.left)) (t : N.val.obj (.op U)) :
    N.val.map k.op t =
      eqToHom (congrArg (fun W : SmallEtale B S hS A.1 ↦ N.val.presheaf.obj (.op W)) E) t := by
  subst E
  obtain rfl : k = 𝟙 U := ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (eq_of_heq hk))
  simp only [eqToHom_refl, op_id]
  exact CategoryTheory.congr_fun (N.val.map_id (.op U)) t

/-- Let `θ₀` be the isomorphism of `G` with the pullback of `M` given by an isomorphism `τ₀` of the
restriction of `M` with `G`. On sections, `θ₀` is the inverse of `τ₀`. -/
theorem etaleSect_theta_val_app {A C : AlgebraicSpaces B S hS} (g : A ⟶ C)
    (hg : IsEtale B S hS g.hom) (M : Modules.{u, u} B S hS C.1 C.2)
    (G : Modules.{u, u} B S hS A.1 A.2)
    (τ₀ : (etaleModulePullback.{u, u} B S hS g hg).obj M ≅ G)
    (θ₀ : G ≅ (modulePullback B S hS g).obj M)
    (hθ₀ : θ₀.hom = τ₀.inv ≫ ((modulePullbackIsoEtaleModulePullback B S hS g hg).app M).inv)
    (U : SmallEtale B S hS A.1) (s : G.val.obj (.op U)) :
    etaleSect B S hS g hg M U (θ₀.hom.val.app (.op U) s) = τ₀.inv.val.app (.op U) s := by
  have h1 : θ₀.hom.val.app (.op U) s =
      ((modulePullbackIsoEtaleModulePullback B S hS g hg).inv.app M).val.app (.op U)
        (τ₀.inv.val.app (.op U) s) :=
    congrArg (fun q : G ⟶ (modulePullback B S hS g).obj M ↦ q.val.app (.op U) s) hθ₀
  rw [h1]
  exact natIso_hom_inv_val_app B S hS (modulePullbackIsoEtaleModulePullback B S hS g hg) M U
    (τ₀.inv.val.app (.op U) s)

/-- On sections, the pullback of the isomorphism `θ₀` along an étale morphism is the inverse of
`τ₀`. -/
theorem etaleSect_etaleSect_map_theta {A C P : AlgebraicSpaces B S hS} (b : P ⟶ A)
    (hb : IsEtale B S hS b.hom) (g : A ⟶ C) (hg : IsEtale B S hS g.hom)
    (M : Modules.{u, u} B S hS C.1 C.2) (G : Modules.{u, u} B S hS A.1 A.2)
    (τ₀ : (etaleModulePullback.{u, u} B S hS g hg).obj M ≅ G)
    (θ₀ : G ≅ (modulePullback B S hS g).obj M)
    (hθ₀ : θ₀.hom = τ₀.inv ≫ ((modulePullbackIsoEtaleModulePullback B S hS g hg).app M).inv)
    (Z : SmallEtale B S hS P.1) (x : ((modulePullback B S hS b).obj G).val.obj (.op Z)) :
    etaleSect B S hS g hg M ((smallEtalePostcomp B S hS b hb).obj Z)
        (etaleSect B S hS b hb ((modulePullback B S hS g).obj M) Z
          (((modulePullback B S hS b).map θ₀.hom).val.app (.op Z) x)) =
      τ₀.inv.val.app (.op ((smallEtalePostcomp B S hS b hb).obj Z))
        (etaleSect B S hS b hb G Z x) :=
  (congrArg (etaleSect B S hS g hg M ((smallEtalePostcomp B S hS b hb).obj Z))
      (etaleSect_map B S hS b hb θ₀.hom Z x)).trans
    (etaleSect_theta_val_app B S hS g hg M G τ₀ θ₀ hθ₀
      ((smallEtalePostcomp B S hS b hb).obj Z) (etaleSect B S hS b hb G Z x))

/-- On sections over a chart `Z` of `Yᵢ ×_X Yⱼ`, the pullback of `θᵢ` followed by the canonical
comparison is the inverse of `τᵢ` followed by the restriction of `M` along `pairChartConnect`. -/
theorem canonicalComparison_map_theta_reading
    (D : DescentDatum B S hS Yi f) (M : Modules.{u, u} B S hS X.1 X.2)
    (τ : ∀ i, (etaleModulePullback.{u, u} B S hS (f i) (hf i)).obj M ≅ D.F i)
    (θ : ∀ i, D.F i ≅ (modulePullback B S hS (f i)).obj M)
    (hθ : ∀ i, (θ i).hom = (τ i).inv ≫
      ((modulePullbackIsoEtaleModulePullback B S hS (f i) (hf i)).app M).inv)
    (i j : I) (Z : SmallEtale B S hS (pair B S hS Yi f i j).1)
    (m : ((modulePullback B S hS (pairFst B S hS Yi f i j)).obj (D.F i)).val.obj (.op Z)) :
    etaleSect B S hS (f j) (hf j) M
        ((smallEtalePostcomp B S hS (pairSnd B S hS Yi f i j)
          (isEtale_pairSnd B S hS Yi f hf i j)).obj Z)
        (etaleSect B S hS (pairSnd B S hS Yi f i j) (isEtale_pairSnd B S hS Yi f hf i j)
          ((modulePullback B S hS (f j)).obj M) Z
          ((canonicalComparison (pairFst B S hS Yi f i j) (pairSnd B S hS Yi f i j) (f i) (f j)
              (pair_condition B S hS Yi f i j) M).hom.val.app (.op Z)
            (((modulePullback B S hS (pairFst B S hS Yi f i j)).map (θ i).hom).val.app
              (.op Z) m))) =
      M.val.map (pairChartConnect B S hS Yi f hf Z).op
        ((τ i).inv.val.app
          (.op ((smallEtalePostcomp B S hS (pairFst B S hS Yi f i j)
            (isEtale_pairFst B S hS Yi f hf i j)).obj Z))
          (etaleSect B S hS (pairFst B S hS Yi f i j) (isEtale_pairFst B S hS Yi f hf i j)
            (D.F i) Z m)) := by
  rw [canonicalComparison_etaleSect B S hS
      (pairFst B S hS Yi f i j) (pairSnd B S hS Yi f i j) (f i) (f j)
      (pair_condition B S hS Yi f i j) (isEtale_pairFst B S hS Yi f hf i j)
      (isEtale_pairSnd B S hS Yi f hf i j) (hf i) (hf j)
      (isEtale_comp B S hS (isEtale_pairFst B S hS Yi f hf i j) (hf i))
      (isEtale_comp B S hS (isEtale_pairSnd B S hS Yi f hf i j) (hf j))
      M Z,
    etaleSect_etaleSect_map_theta B S hS (pairFst B S hS Yi f i j)
      (isEtale_pairFst B S hS Yi f hf i j) (f i) (hf i) M (D.F i) (τ i) (θ i) (hθ i) Z m]
  exact (val_map_eq_eqToHom_of_hom_left_id B S hS M
    (smallEtalePostcomp_obj_congr B S hS
      (isEtale_comp B S hS (isEtale_pairFst B S hS Yi f hf i j) (hf i))
      (isEtale_comp B S hS (isEtale_pairSnd B S hS Yi f hf i j) (hf j))
      (pair_condition B S hS Yi f i j) Z)
    (pairChartConnect B S hS Yi f hf Z)
    (heq_of_eq (pairChartConnect_hom_left B S hS Yi f hf Z)) _).symm

/-- `transition_naturality_of_pairReading` on sections over a chart of `Yᵢ ×_X Yⱼ`. -/
theorem transition_naturality_val_app_of_pairReading
    (D : DescentDatum B S hS Yi f) (M : Modules.{u, u} B S hS X.1 X.2)
    (τ : ∀ i, (etaleModulePullback.{u, u} B S hS (f i) (hf i)).obj M ≅ D.F i)
    (θ : ∀ i, D.F i ≅ (modulePullback B S hS (f i)).obj M)
    (hθ : ∀ i, (θ i).hom = (τ i).inv ≫
      ((modulePullbackIsoEtaleModulePullback B S hS (f i) (hf i)).app M).inv)
    (hT : ∀ (i j : I) (Z : SmallEtale B S hS (pair B S hS Yi f i j).1)
        (σ : M.val.obj (.op ((smallEtalePostcomp B S hS (f i) (hf i)).obj
          ((smallEtalePostcomp B S hS (pairFst B S hS Yi f i j)
            (isEtale_pairFst B S hS Yi f hf i j)).obj Z)))),
      (τ j).hom.val.app
          (.op ((smallEtalePostcomp B S hS (pairSnd B S hS Yi f i j)
            (isEtale_pairSnd B S hS Yi f hf i j)).obj Z))
          (M.val.map (pairChartConnect B S hS Yi f hf Z).op σ) =
        etaleSect B S hS (pairSnd B S hS Yi f i j)
            (isEtale_pairSnd B S hS Yi f hf i j) (D.F j) Z
          ((D.transition i j).hom.val.app (.op Z)
            (etaleSectInv B S hS (pairFst B S hS Yi f i j)
              (isEtale_pairFst B S hS Yi f hf i j) (D.F i) Z
              ((τ i).hom.val.app
                (.op ((smallEtalePostcomp B S hS (pairFst B S hS Yi f i j)
                  (isEtale_pairFst B S hS Yi f hf i j)).obj Z)) σ))))
    (i j : I) (Z : SmallEtale B S hS (pair B S hS Yi f i j).1)
    (m : ((modulePullback B S hS (pairFst B S hS Yi f i j)).obj (D.F i)).val.obj (.op Z)) :
    (canonicalComparison (pairFst B S hS Yi f i j) (pairSnd B S hS Yi f i j) (f i) (f j)
          (pair_condition B S hS Yi f i j) M).hom.val.app (.op Z)
        (((modulePullback B S hS (pairFst B S hS Yi f i j)).map (θ i).hom).val.app (.op Z) m) =
      ((modulePullback B S hS (pairSnd B S hS Yi f i j)).map (θ j).hom).val.app (.op Z)
        ((D.transition i j).hom.val.app (.op Z) m) := by
  refine etaleSect_injective B S hS (pairSnd B S hS Yi f i j)
    (isEtale_pairSnd B S hS Yi f hf i j) ((modulePullback B S hS (f j)).obj M) Z ?_
  refine etaleSect_injective B S hS (f j) (hf j) M
    ((smallEtalePostcomp B S hS (pairSnd B S hS Yi f i j)
      (isEtale_pairSnd B S hS Yi f hf i j)).obj Z) ?_
  rw [canonicalComparison_map_theta_reading B S hS Yi f hf D M τ θ hθ i j Z m,
    etaleSect_etaleSect_map_theta B S hS (pairSnd B S hS Yi f i j)
      (isEtale_pairSnd B S hS Yi f hf i j) (f j) (hf j) M (D.F j) (τ j) (θ j) (hθ j) Z
      ((D.transition i j).hom.val.app (.op Z) m)]
  have hTi := hT i j Z
    ((τ i).inv.val.app
      (.op ((smallEtalePostcomp B S hS (pairFst B S hS Yi f i j)
        (isEtale_pairFst B S hS Yi f hf i j)).obj Z))
      (etaleSect B S hS (pairFst B S hS Yi f i j) (isEtale_pairFst B S hS Yi f hf i j)
        (D.F i) Z m))
  rw [DCAG.SheafOfModules.hom_val_app_inv_val_app, etaleSectInv_etaleSect] at hTi
  exact (SheafOfModules.iso_inv_hom_app_apply (τ j) _ _).symm.trans
    (congrArg ((τ j).inv.val.app _) hTi)

/-- Let `τᵢ` be isomorphisms of the restrictions of a module `M` with the modules of a descent
datum `D`, compatible with the transition isomorphisms of `D` on sections over the charts of the
`Yᵢ ×_X Yⱼ`. Then the isomorphisms `θᵢ` with the pullbacks of `M` commute with the transition
isomorphisms of `D` and the canonical comparisons. -/
theorem transition_naturality_of_pairReading
    (D : DescentDatum B S hS Yi f) (M : Modules.{u, u} B S hS X.1 X.2)
    (τ : ∀ i, (etaleModulePullback.{u, u} B S hS (f i) (hf i)).obj M ≅ D.F i)
    (θ : ∀ i, D.F i ≅ (modulePullback B S hS (f i)).obj M)
    (hθ : ∀ i, (θ i).hom = (τ i).inv ≫
      ((modulePullbackIsoEtaleModulePullback B S hS (f i) (hf i)).app M).inv)
    (hT : ∀ (i j : I) (Z : SmallEtale B S hS (pair B S hS Yi f i j).1)
        (σ : M.val.obj (.op ((smallEtalePostcomp B S hS (f i) (hf i)).obj
          ((smallEtalePostcomp B S hS (pairFst B S hS Yi f i j)
            (isEtale_pairFst B S hS Yi f hf i j)).obj Z)))),
      (τ j).hom.val.app
          (.op ((smallEtalePostcomp B S hS (pairSnd B S hS Yi f i j)
            (isEtale_pairSnd B S hS Yi f hf i j)).obj Z))
          (M.val.map (pairChartConnect B S hS Yi f hf Z).op σ) =
        etaleSect B S hS (pairSnd B S hS Yi f i j)
            (isEtale_pairSnd B S hS Yi f hf i j) (D.F j) Z
          ((D.transition i j).hom.val.app (.op Z)
            (etaleSectInv B S hS (pairFst B S hS Yi f i j)
              (isEtale_pairFst B S hS Yi f hf i j) (D.F i) Z
              ((τ i).hom.val.app
                (.op ((smallEtalePostcomp B S hS (pairFst B S hS Yi f i j)
                  (isEtale_pairFst B S hS Yi f hf i j)).obj Z)) σ))))
    (i j : I) :
    (modulePullback B S hS (pairFst B S hS Yi f i j)).map (θ i).hom ≫
        (canonicalComparison (pairFst B S hS Yi f i j) (pairSnd B S hS Yi f i j) (f i) (f j)
          (pair_condition B S hS Yi f i j) M).hom =
      (D.transition i j).hom ≫
        (modulePullback B S hS (pairSnd B S hS Yi f i j)).map (θ j).hom :=
  hom_ext_of_val_app B S hS fun Z ↦ ModuleCat.hom_ext <| LinearMap.ext fun m ↦
    ((comp_val_app B S hS _ _ Z m).trans
      (transition_naturality_val_app_of_pairReading B S hS Yi f hf D M τ θ hθ hT i j Z m)).trans
      (comp_val_app B S hS _ _ Z m).symm

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
