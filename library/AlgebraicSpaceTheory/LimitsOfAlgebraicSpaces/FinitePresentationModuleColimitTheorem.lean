/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FinitePresentationModuleColimitTheorem.lean and
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FinitePresentationModuleEssSurj.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statements and the proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.SchemeCoverings
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.RepresentedZariskiModuleBase
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationModuleColimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SiteConventionAlgebraicLimit
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportFlatPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.InvertibleModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.ModulePullbackAlongIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FinitePresentationEtaleDescentSurjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportMonoEpi
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringAtlas
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FpqcCoverings
public import SchemeTheory.PicardSchemesOfCurves.Group
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons

/-!
# Finitely presented modules on a limit of algebraic spaces

Let `X = lim X_i` be a cofiltered limit of quasi-compact and quasi-separated algebraic spaces with
affine transition morphisms.  The category of finitely presented modules on `X` is the colimit of
those of the `X_i`.

## Main results

* `AlgebraicGeometry.Space.finitePresentationModule_isColimit_of_isLimit`

## References

* [Stacks Project, Tag 07V7](https://stacks.math.columbia.edu/tag/07V7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

open QuasiCoherentDescent

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Descent of modules along an étale covering -/

section ModuleDescent

variable {U X V K : AlgebraicSpaces B S hS} {g : U ⟶ X} {κ₁ κ₂ : K ⟶ U} {q : U ⟶ V} {k₁ k₂ : K ⟶ V}
  {G : Modules.{u, u} B S hS V.1 V.2}

/-- Let `ψ` be a morphism between the two inverse images of `G` to `K = U ×_X U`, whose restrictions
to the test spaces satisfy the cocycle condition and are the identity on the diagonal.  Then `ψ` is
an isomorphism. -/
private theorem exists_inverse_of_cocycle (sq : IsPullback κ₁ κ₂ g g) (h₁ : κ₁ ≫ q = k₁)
    (h₂ : κ₂ ≫ q = k₂)
    (ψ : (modulePullback B S hS k₁).obj G ⟶ (modulePullback B S hS k₂).obj G)
    (hid : ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ K) (r : T ⟶ V) (h : t ≫ k₁ = r)
      (h' : t ≫ k₂ = r), t ≫ κ₁ = t ≫ κ₂ → moduleHomRestrict t h h' ψ = 𝟙 _)
    (hcoc : ∀ (T : AlgebraicSpaces B S hS) (t₁ t₂ t₃ : T ⟶ K) (r₁ r₂ r₃ : T ⟶ V) (e₁ : t₁ ≫ k₁ = r₁)
      (e₂ : t₁ ≫ k₂ = r₂) (e₃ : t₂ ≫ k₁ = r₂) (e₄ : t₂ ≫ k₂ = r₃) (e₅ : t₃ ≫ k₁ = r₁)
      (e₆ : t₃ ≫ k₂ = r₃), t₁ ≫ κ₁ = t₃ ≫ κ₁ → t₁ ≫ κ₂ = t₂ ≫ κ₁ → t₂ ≫ κ₂ = t₃ ≫ κ₂ →
        moduleHomRestrict t₁ e₁ e₂ ψ ≫ moduleHomRestrict t₂ e₃ e₄ ψ =
          moduleHomRestrict t₃ e₅ e₆ ψ) :
    ∃ ψ' : (modulePullback B S hS k₂).obj G ⟶ (modulePullback B S hS k₁).obj G,
      ψ ≫ ψ' = 𝟙 _ ∧ ψ' ≫ ψ = 𝟙 _ := by
  let σ : K ⟶ K := sq.lift κ₂ κ₁ sq.w.symm
  have hσ₁ : σ ≫ κ₁ = κ₂ := sq.lift_fst _ _ _
  have hσ₂ : σ ≫ κ₂ = κ₁ := sq.lift_snd _ _ _
  let δ (a : K ⟶ U) : K ⟶ K := sq.lift a a rfl
  have hδ₁ (a : K ⟶ U) : δ a ≫ κ₁ = a := sq.lift_fst _ _ _
  have hδ₂ (a : K ⟶ U) : δ a ≫ κ₂ = a := sq.lift_snd _ _ _
  have e₁ : σ ≫ k₁ = k₂ := by rw [← h₁, ← Category.assoc, hσ₁, h₂]
  have e₂ : σ ≫ k₂ = k₁ := by rw [← h₂, ← Category.assoc, hσ₂, h₁]
  have d₁ (a : K ⟶ U) {r : K ⟶ V} (h : a ≫ q = r) : δ a ≫ k₁ = r := by
    rw [← h₁, ← Category.assoc, hδ₁, h]
  have d₂ (a : K ⟶ U) {r : K ⟶ V} (h : a ≫ q = r) : δ a ≫ k₂ = r := by
    rw [← h₂, ← Category.assoc, hδ₂, h]
  have h1 := Category.id_comp k₁
  have h2 := Category.id_comp k₂
  refine ⟨moduleHomRestrict σ e₁ e₂ ψ, ?_, ?_⟩
  · have := hcoc K (𝟙 K) σ (δ κ₁) k₁ k₂ k₁ h1 h2 e₁ e₂ (d₁ _ h₁) (d₂ _ h₁)
      (by rw [hδ₁, Category.id_comp]) (by rw [hσ₁, Category.id_comp]) (by rw [hσ₂, hδ₂])
    rwa [moduleHomRestrict_id_left, hid K _ _ _ _ (by rw [hδ₁, hδ₂])] at this
  · have := hcoc K σ (𝟙 K) (δ κ₂) k₂ k₁ k₂ e₁ e₂ h1 h2 (d₁ _ h₂) (d₂ _ h₂)
      (by rw [hδ₁, hσ₁]) (by rw [hσ₂, Category.id_comp]) (by rw [hδ₂, Category.id_comp])
    rwa [moduleHomRestrict_id_left, hid K _ _ _ _ (by rw [hδ₁, hδ₂])] at this

/-- The images under `moduleHomFlatten⁻¹` of inverse isomorphisms are inverse. -/
private theorem moduleHomFlatten_symm_comp_eq_id {a b : K ⟶ U}
    {x : (modulePullback B S hS (a ≫ q)).obj G ⟶ (modulePullback B S hS (b ≫ q)).obj G}
    {y : (modulePullback B S hS (b ≫ q)).obj G ⟶ (modulePullback B S hS (a ≫ q)).obj G}
    (h : x ≫ y = 𝟙 _) :
    (moduleHomFlatten rfl rfl).symm x ≫ (moduleHomFlatten rfl rfl).symm y = 𝟙 _ := by
  apply (moduleHomFlatten (f₁ := q) (f₂ := q) rfl rfl).injective
  rw [moduleHomFlatten_comp rfl rfl rfl, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h,
    moduleHomFlatten_id]

/-- Restriction commutes with `moduleHomFlatten⁻¹`. -/
private theorem moduleHomFlatten_restrict_symm {T : AlgebraicSpaces B S hS} {a b : K ⟶ U}
    (ψ : (modulePullback B S hS (a ≫ q)).obj G ⟶ (modulePullback B S hS (b ≫ q)).obj G) {v : T ⟶ K}
    {x y : T ⟶ U} (hx : v ≫ a = x) (hy : v ≫ b = y) :
    moduleHomFlatten rfl rfl (moduleHomRestrict v hx hy ((moduleHomFlatten rfl rfl).symm ψ)) =
      moduleHomRestrict v (by rw [← hx, Category.assoc]) (by rw [← hy, Category.assoc]) ψ := by
  rw [← moduleHomRestrict_moduleHomFlatten rfl rfl v hx hy, Equiv.apply_symm_apply]

/-- Let `U ⟶ X` be an étale covering, `κ₁`, `κ₂` the projections of `U ×_X U`, and `q : U ⟶ V`.  Let
`ψ : (κ₁ ≫ q)^*G ⟶ (κ₂ ≫ q)^*G` satisfy the cocycle condition and be the identity on the diagonal.
Then `q^*G` is the inverse image of a finitely presented module on `X`, compatibly with `ψ`. -/
private theorem exists_module_descent
    (hg : IsEtaleCovering B S hS (fun _ : Unit ↦ U.1) (fun _ ↦ g.hom))
    {κ₁ κ₂ : pair B S hS (fun _ : Unit ↦ U) (fun _ ↦ g) () () ⟶ U}
    (hκ₁ : κ₁ = pairFst B S hS (fun _ : Unit ↦ U) (fun _ ↦ g) () ())
    (hκ₂ : κ₂ = pairSnd B S hS (fun _ : Unit ↦ U) (fun _ ↦ g) () ())
    (sq : IsPullback κ₁ κ₂ g g) (hG : G.IsFinitePresentationOnSite)
    (ψ : (modulePullback B S hS (κ₁ ≫ q)).obj G ⟶ (modulePullback B S hS (κ₂ ≫ q)).obj G)
    (hid : ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ _) (r : T ⟶ V) (h : t ≫ κ₁ ≫ q = r)
      (h' : t ≫ κ₂ ≫ q = r), t ≫ κ₁ = t ≫ κ₂ → moduleHomRestrict t h h' ψ = 𝟙 _)
    (hcoc : ∀ (T : AlgebraicSpaces B S hS) (t₁ t₂ t₃ : T ⟶ _) (r₁ r₂ r₃ : T ⟶ V)
      (e₁ : t₁ ≫ κ₁ ≫ q = r₁) (e₂ : t₁ ≫ κ₂ ≫ q = r₂) (e₃ : t₂ ≫ κ₁ ≫ q = r₂)
      (e₄ : t₂ ≫ κ₂ ≫ q = r₃) (e₅ : t₃ ≫ κ₁ ≫ q = r₁) (e₆ : t₃ ≫ κ₂ ≫ q = r₃),
      t₁ ≫ κ₁ = t₃ ≫ κ₁ → t₁ ≫ κ₂ = t₂ ≫ κ₁ → t₂ ≫ κ₂ = t₃ ≫ κ₂ →
        moduleHomRestrict t₁ e₁ e₂ ψ ≫ moduleHomRestrict t₂ e₃ e₄ ψ =
          moduleHomRestrict t₃ e₅ e₆ ψ) :
    ∃ (Q : Modules.{u, u} B S hS X.1 X.2) (_ : Q.IsFinitePresentationOnSite)
      (α : (modulePullback B S hS q).obj G ≅ (modulePullback B S hS g).obj Q),
      (modulePullback B S hS κ₁).map α.hom ≫ (canonicalComparison κ₁ κ₂ g g sq.w Q).hom =
        (moduleHomFlatten rfl rfl).symm ψ ≫ (modulePullback B S hS κ₂).map α.hom := by
  obtain ⟨ψ', h₁, h₂⟩ := exists_inverse_of_cocycle sq rfl rfl ψ hid hcoc
  subst hκ₁ hκ₂
  have hG' := isFinitePresentationOnSite_modulePullback B S hS q G hG
  have h₃ := moduleHomFlatten_symm_comp_eq_id h₁
  have h₄ := moduleHomFlatten_symm_comp_eq_id h₂
  have e (Q : Modules.{u, u} B S hS X.1 X.2) : canonicalComparison _ _ g g sq.w Q =
      canonicalComparison _ _ g g
        (pair_condition B S hS (fun _ : Unit ↦ U) (fun _ ↦ g) () ()) Q := rfl
  obtain ⟨Q, hQ, α, hα⟩ := exists_descent_of_isEtale B S hS g (hg.etale ()) hg hg.isSurjective hG'
    _ _ h₃ h₄ fun T vi vj vk vij vjk vik hij₀ hij₁ hjk₀ hjk₁ hik₀ hik₁ ↦ by
      apply (moduleHomFlatten (f₁ := q) (f₂ := q) rfl rfl).injective
      rw [moduleHomFlatten_comp rfl rfl rfl, moduleHomFlatten_restrict_symm,
        moduleHomFlatten_restrict_symm, moduleHomFlatten_restrict_symm]
      have e {K : AlgebraicSpaces B S hS} {v : T ⟶ K} {κ : K ⟶ U} {w : T ⟶ U} (h : v ≫ κ = w) :
          v ≫ κ ≫ q = w ≫ q := by rw [← h, Category.assoc]
      refine Eq.trans (congrArg₂ (· ≫ ·) ?_ ?_) ((hcoc T vij vjk vik (vi ≫ q) (vj ≫ q) (vk ≫ q)
        (e hij₀) (e hij₁) (e hjk₀) (e hjk₁) (e hik₀) (e hik₁) (hij₀.trans hik₀.symm)
        (hij₁.trans hjk₀.symm) (hjk₁.trans hik₁.symm)).trans ?_) <;> rfl
  exact ⟨Q, hQ, α, by rw [e]; exact hα⟩

/-- The compatibility of `exists_module_descent`, on test spaces. -/
private theorem moduleHomRestrict_eq_of_canonicalComparison {Q : Modules.{u, u} B S hS X.1 X.2}
    (hκ : κ₁ ≫ g = κ₂ ≫ g)
    {ψ : (modulePullback B S hS (κ₁ ≫ q)).obj G ⟶ (modulePullback B S hS (κ₂ ≫ q)).obj G}
    {α : (modulePullback B S hS q).obj G ≅ (modulePullback B S hS g).obj Q}
    (hα : (modulePullback B S hS κ₁).map α.hom ≫ (canonicalComparison κ₁ κ₂ g g hκ Q).hom =
      (moduleHomFlatten rfl rfl).symm ψ ≫ (modulePullback B S hS κ₂).map α.hom)
    {T : AlgebraicSpaces B S hS} (t : T ⟶ K) {x y : T ⟶ U} {r₁ r₂ : T ⟶ V} {s : T ⟶ X}
    (hx : t ≫ κ₁ = x) (hy : t ≫ κ₂ = y) (a₁ : x ≫ q = r₁) (a₂ : y ≫ q = r₂) (b₁ : x ≫ g = s)
    (b₂ : y ≫ g = s) :
    moduleHomRestrict x a₁ b₁ α.hom =
      moduleHomRestrict t (by rw [← Category.assoc, hx, a₁]) (by rw [← Category.assoc, hy, a₂]) ψ ≫
        moduleHomRestrict y a₂ b₂ α.hom := by
  have key := congrArg (moduleHomFlatten (f₁ := q) (f₂ := g) rfl hκ.symm) hα
  rw [moduleHomFlatten_comp rfl rfl hκ.symm, moduleHomFlatten_comp rfl rfl hκ.symm,
    moduleHomFlatten_canonicalComparison, Category.comp_id, moduleHomFlatten_map,
    moduleHomFlatten_map, Equiv.apply_symm_apply] at key
  have e₁ : t ≫ κ₁ ≫ q = r₁ := by rw [← Category.assoc, hx, a₁]
  have e₂ : t ≫ κ₂ ≫ q = r₂ := by rw [← Category.assoc, hy, a₂]
  have e₃ : t ≫ κ₁ ≫ g = s := by rw [← Category.assoc, hx, b₁]
  have h := (congrArg (moduleHomRestrict t e₁ e₃) key).trans
    (moduleHomRestrict_comp t e₁ e₂ e₃ ψ (moduleHomRestrict κ₂ rfl hκ.symm α.hom))
  rw [moduleHomRestrict_moduleHomRestrict κ₁ t hx, moduleHomRestrict_moduleHomRestrict κ₂ t hy] at h
  exact h.trans (congrArg₂ (· ≫ ·) rfl rfl)

/-- If `u = (x⁻¹ ≫ y) ≫ u'`, then `x ≫ u = y ≫ u'`. -/
private theorem hom_comp_eq_of_eq {C : Type*} [Category* C] {A A' B₁ B₂ : C} (x : A ≅ B₁)
    {y : A ⟶ B₂} {u : B₁ ⟶ A'} {u' : B₂ ⟶ A'} (h : u = (x.inv ≫ y) ≫ u') : x.hom ≫ u = y ≫ u' := by
  simp [h]

/-- Let `η : t^*F ≅ π^*G` on `W` and `α : q^*G ≅ g^*Q` on `U`, and `ν : W ⟶ U` over `V`.  If the
transition morphism of `α` between two points `a ≫ ν` and `b ≫ ν` is that of `η` between `a` and
`b`, then the restrictions of `t^*F ≅ (ν ≫ g)^*Q` along `a` and `b` agree. -/
private theorem moduleHomRestrict_trans_eq {W Y T : AlgebraicSpaces B S hS} {t : W ⟶ Y} {π : W ⟶ V}
    {F : Modules.{u, u} B S hS Y.1 Y.2} {Q : Modules.{u, u} B S hS X.1 X.2}
    (η : (modulePullback B S hS t).obj F ≅ (modulePullback B S hS π).obj G)
    (α : (modulePullback B S hS q).obj G ≅ (modulePullback B S hS g).obj Q) {ν : W ⟶ U} {h : W ⟶ X}
    (hν : ν ≫ q = π) (hν' : ν ≫ g = h) {a b : T ⟶ W} {z : T ⟶ Y} {z' : T ⟶ X} (ha : a ≫ t = z)
    (ha' : a ≫ h = z') (hb : b ≫ t = z) (hb' : b ≫ h = z') (haq : (a ≫ ν) ≫ q = a ≫ π)
    (hag : (a ≫ ν) ≫ g = z') (hbq : (b ≫ ν) ≫ q = b ≫ π) (hbg : (b ≫ ν) ≫ g = z')
    (hα : moduleHomRestrict (a ≫ ν) haq hag α.hom =
      (moduleHomRestrict a rfl ha η.inv ≫ moduleHomRestrict b hb rfl η.hom) ≫
        moduleHomRestrict (b ≫ ν) hbq hbg α.hom) :
    moduleHomRestrict a ha ha' (η.hom ≫ moduleHomRestrict ν hν hν' α.hom) =
      moduleHomRestrict b hb hb' (η.hom ≫ moduleHomRestrict ν hν hν' α.hom) := by
  have key {a : T ⟶ W} (ha : a ≫ t = z) (ha' : a ≫ h = z') (haq : (a ≫ ν) ≫ q = a ≫ π)
      (hag : (a ≫ ν) ≫ g = z') :
      moduleHomRestrict a ha ha' (η.hom ≫ moduleHomRestrict ν hν hν' α.hom) =
        moduleHomRestrict a ha rfl η.hom ≫ moduleHomRestrict (a ≫ ν) haq hag α.hom :=
    (moduleHomRestrict_comp a ha rfl ha' _ _).trans
      (congrArg (_ ≫ ·) (moduleHomRestrict_moduleHomRestrict ν a rfl hν hν' rfl ha' _))
  exact (key ha ha' haq hag).trans
    ((hom_comp_eq_of_eq (moduleIsoRestrict a ha rfl η) hα).trans (key hb hb' hbq hbg).symm)

/-- Let `V = X ×_Y U` be an étale covering of `X`, and let `θ τ x y : x^*G ⟶ y^*G` be natural
morphisms for the points `x`, `y` of `U` over a point `τ` of `X`, with the cocycle condition and
with `θ τ x x = 𝟙`.  Then the inverse image of `G` to `V` is that of a finitely presented module on
`X`, with `θ` as transition morphisms. -/
private theorem exists_module_of_transition {X Y U V : AlgebraicSpaces B S hS} {m : X ⟶ Y}
    {s : U ⟶ Y} {g : V ⟶ X} {w : V ⟶ U} (sqV : IsPullback g w m s)
    (hg : IsEtaleCovering B S hS (fun _ : Unit ↦ V.1) (fun _ ↦ g.hom))
    {G : Modules.{u, u} B S hS U.1 U.2} (hG : G.IsFinitePresentationOnSite)
    {θ : ∀ {T : AlgebraicSpaces B S hS} (τ : T ⟶ X) (x y : T ⟶ U), τ ≫ m = x ≫ s → τ ≫ m = y ≫ s →
      ((modulePullback B S hS x).obj G ⟶ (modulePullback B S hS y).obj G)}
    (hθ : ∀ {T T' : AlgebraicSpaces B S hS} (f : T' ⟶ T) (τ : T ⟶ X) (x y : T ⟶ U) (hx) (hy)
      (τ' : T' ⟶ X) (x' y' : T' ⟶ U) (hx') (hy') (_ : f ≫ τ = τ') (fx : f ≫ x = x')
      (fy : f ≫ y = y'), moduleHomRestrict f fx fy (θ τ x y hx hy) = θ τ' x' y' hx' hy')
    (hid : ∀ {T : AlgebraicSpaces B S hS} (τ : T ⟶ X) (x : T ⟶ U) (hx), θ τ x x hx hx = 𝟙 _)
    (hcoc : ∀ {T : AlgebraicSpaces B S hS} (τ : T ⟶ X) (x y y' : T ⟶ U) (hx) (hy) (hy'),
      θ τ x y hx hy ≫ θ τ y y' hy hy' = θ τ x y' hx hy') :
    ∃ (Q : Modules.{u, u} B S hS X.1 X.2) (_ : Q.IsFinitePresentationOnSite)
      (α : (modulePullback B S hS w).obj G ≅ (modulePullback B S hS g).obj Q),
      ∀ {T : AlgebraicSpaces B S hS} {x y : T ⟶ V} {τ : T ⟶ X} {x' y' : T ⟶ U} (hx : x ≫ g = τ)
        (hy : y ≫ g = τ) (hx' : x ≫ w = x') (hy' : y ≫ w = y') (h) (h'),
        moduleHomRestrict x hx' hx α.hom = θ τ x' y' h h' ≫ moduleHomRestrict y hy' hy α.hom := by
  obtain ⟨κ₁, κ₂, hκ₁, hκ₂, sqK⟩ : ∃ κ₁ κ₂ : pair B S hS (fun _ : Unit ↦ V) (fun _ ↦ g) () () ⟶ V,
      κ₁ = pairFst B S hS (fun _ : Unit ↦ V) (fun _ ↦ g) () () ∧
        κ₂ = pairSnd B S hS (fun _ : Unit ↦ V) (fun _ ↦ g) () () ∧ IsPullback κ₁ κ₂ g g :=
    ⟨_, _, rfl, rfl, AlgebraicSpaces.isPullback_fiberProduct B S hS g g⟩
  have hτ {T : AlgebraicSpaces B S hS} {a : T ⟶ X} {x : T ⟶ V} (h : a = x ≫ g) {r : T ⟶ U}
      (hr : x ≫ w = r) : a ≫ m = r ≫ s := by
    rw [h, ← hr, Category.assoc, sqV.w, Category.assoc]
  obtain ⟨Q, hQ, α, hα⟩ := exists_module_descent hg hκ₁ hκ₂ sqK hG
    (θ (κ₁ ≫ g) (κ₁ ≫ w) (κ₂ ≫ w) (hτ rfl rfl) (hτ sqK.w rfl))
    (fun T v r h h' hv ↦ by
      have hr := hτ rfl ((Category.assoc v κ₁ w).trans h)
      exact (hθ v _ _ _ _ _ _ r r hr hr (Category.assoc _ _ _).symm h h').trans (hid _ _ _))
    (fun T v₁ v₂ v₃ r₁ r₂ r₃ e₁ e₂ e₃ e₄ e₅ e₆ h₁ h₂ h₃ ↦ by
      have h₄ : (v₁ ≫ κ₁) ≫ g = v₂ ≫ κ₁ ≫ g := by
        rw [Category.assoc, sqK.w, ← Category.assoc, h₂, Category.assoc, sqK.w]
      have h₅ : (v₁ ≫ κ₁) ≫ g = (v₂ ≫ κ₂) ≫ g :=
        h₄.trans (by rw [sqK.w, Category.assoc])
      have c₁ := hτ (Eq.refl ((v₁ ≫ κ₁) ≫ g)) ((Category.assoc _ _ _).trans e₁)
      have c₂ := hτ (h₄.trans (Category.assoc _ _ _).symm) ((Category.assoc _ _ _).trans e₃)
      have c₃ := hτ h₅ ((Category.assoc _ _ _).trans e₄)
      exact Eq.trans (congrArg₂ (· ≫ ·)
        (hθ v₁ _ _ _ _ _ _ r₁ r₂ c₁ c₂ (Category.assoc _ _ _).symm e₁ e₂)
        (hθ v₂ _ _ _ _ _ _ r₂ r₃ c₂ c₃ h₄.symm e₃ e₄)) ((hcoc _ r₁ r₂ r₃ _ _ _).trans
          (hθ v₃ _ _ _ _ _ _ r₁ r₃ c₁ c₃ (by rw [h₁, Category.assoc]) e₅ e₆).symm))
  refine ⟨Q, hQ, α, fun {T x y τ x' y'} hx hy hx' hy' h h' ↦ ?_⟩
  let v := sqK.lift x y (hx.trans hy.symm)
  have hv₁ : v ≫ κ₁ = x := sqK.lift_fst _ _ _
  have hv₂ : v ≫ κ₂ = y := sqK.lift_snd _ _ _
  exact (moduleHomRestrict_eq_of_canonicalComparison sqK.w hα v hv₁ hv₂ hx' hy' hx hy).trans
    (congrArg₂ (· ≫ ·) (hθ v _ _ _ _ _ τ x' y' h h' (by rw [← Category.assoc, hv₁, hx]) _ _) rfl)

end ModuleDescent

/-! ### The transition morphisms on a stage -/

section Transition

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ AlgebraicSpaces B S hS}
  {c : Cone D}
  (hD : ∀ {i j : I} (e : i ⟶ j), IsAffineHom B S hS (D.map e).hom)
  (hc : IsLimit ((ObjectProperty.ι _).mapCone c))
  (hL : SiteContainsBaseChangeLimits B S hS (D ⋙ ObjectProperty.ι _))
  (hQs : ∀ i, IsAbsolutelyQuasiSeparated B S hS (D.obj i).1) {l : I}
  {U W : AlgebraicSpaces B S hS} (hU : IsQuasiCompactSpace B S hS U.1)
  (hUqs : IsAbsolutelyQuasiSeparated B S hS U.1)
  {s : U ⟶ D.obj l} {t : W ⟶ c.pt} {π : W ⟶ U} (sq : IsPullback t π (c.π.app l) s)
  {F : Modules.{u, u} B S hS c.pt.1 c.pt.2} {G : Modules.{u, u} B S hS U.1 U.2}
  (hG : G.IsFinitePresentationOnSite)
  (η : (modulePullback B S hS t).obj F ≅ (modulePullback B S hS π).obj G)

omit [IsCofiltered I] in
/-- The points of `X ×_Y (U ×_Y U)`. -/
private theorem exists_lift_of_isPullback {X Y K Q T : AlgebraicSpaces B S hS} {s : U ⟶ Y}
    {κ₁ κ₂ : K ⟶ U} (sqK : IsPullback κ₁ κ₂ s s) {f : X ⟶ Y} {p₁ : Q ⟶ X} {p₂ : Q ⟶ K}
    (sqQ : IsPullback p₁ p₂ f (κ₁ ≫ s)) (τ : T ⟶ X) (x y : T ⟶ U) (hx : τ ≫ f = x ≫ s)
    (hy : τ ≫ f = y ≫ s) : ∃ m : T ⟶ Q, m ≫ p₁ = τ ∧ m ≫ p₂ ≫ κ₁ = x ∧ m ≫ p₂ ≫ κ₂ = y := by
  let k := sqK.lift x y (hx.symm.trans hy)
  have hk : k ≫ κ₁ = x := sqK.lift_fst _ _ _
  refine ⟨sqQ.lift τ k (by rw [← Category.assoc, hk, hx]), sqQ.lift_fst _ _ _, ?_, ?_⟩
  · rw [← Category.assoc, sqQ.lift_snd, hk]
  · rw [← Category.assoc, sqQ.lift_snd, sqK.lift_snd]

omit [IsCofiltered I] in
/-- The points of `X ×_Y (U ×_Y U)` are determined by their three components. -/
private theorem hom_ext_of_isPullback {X Y K Q T : AlgebraicSpaces B S hS} {s : U ⟶ Y}
    {κ₁ κ₂ : K ⟶ U} (sqK : IsPullback κ₁ κ₂ s s) {f : X ⟶ Y} {p₁ : Q ⟶ X} {p₂ : Q ⟶ K}
    (sqQ : IsPullback p₁ p₂ f (κ₁ ≫ s)) {m m' : T ⟶ Q} (h₀ : m ≫ p₁ = m' ≫ p₁)
    (h₁ : m ≫ p₂ ≫ κ₁ = m' ≫ p₂ ≫ κ₁) (h₂ : m ≫ p₂ ≫ κ₂ = m' ≫ p₂ ≫ κ₂) : m = m' :=
  sqQ.hom_ext h₀ (sqK.hom_ext (by simpa only [Category.assoc] using h₁)
    (by simpa only [Category.assoc] using h₂))

omit [IsCofiltered I] in
/-- Let `φ` on `P` be the morphism `μ₁^*(π^*G) ≅ μ₁^*(t^*F) = μ₂^*(t^*F) ≅ μ₂^*(π^*G)` given by `η`,
and let `ψ` on `Q` restrict to `φ` along `v : P ⟶ Q`.  The restriction of `ψ` along a point `n ≫ v`
is given by `η` at the points `n ≫ μ₁` and `n ≫ μ₂` of `W`. -/
private theorem moduleHomRestrict_flatten_eq {X K P Q T : AlgebraicSpaces B S hS} {t : W ⟶ X}
    {F : Modules.{u, u} B S hS X.1 X.2}
    (η : (modulePullback B S hS t).obj F ≅ (modulePullback B S hS π).obj G) {κ₁ κ₂ : K ⟶ U}
    {p : Q ⟶ K} {w : P ⟶ K} {t₀ : P ⟶ X} {μ₁ μ₂ : P ⟶ W} (h₁ : μ₁ ≫ π = w ≫ κ₁) (h₁' : μ₁ ≫ t = t₀)
    (h₂ : μ₂ ≫ π = w ≫ κ₂) (h₂' : μ₂ ≫ t = t₀) {v : P ⟶ Q} (hv : v ≫ p = w)
    {ψ : (modulePullback B S hS p).obj ((modulePullback B S hS κ₁).obj G) ⟶
      (modulePullback B S hS p).obj ((modulePullback B S hS κ₂).obj G)}
    (hψ : moduleHomRestrict v hv hv ψ = (moduleHomFlatten rfl rfl).symm
      (moduleHomRestrict μ₁ h₁ h₁' η.inv ≫ moduleHomRestrict μ₂ h₂' h₂ η.hom))
    (n : T ⟶ P) {m : T ⟶ Q} (hm : n ≫ v = m) {a b : T ⟶ W} (ha : n ≫ μ₁ = a) (hb : n ≫ μ₂ = b)
    {x y : T ⟶ U} {z : T ⟶ X} (hx : m ≫ p ≫ κ₁ = x) (hy : m ≫ p ≫ κ₂ = y) (hax : a ≫ π = x)
    (haz : a ≫ t = z) (hby : b ≫ π = y) (hbz : b ≫ t = z) :
    moduleHomRestrict m hx hy (moduleHomFlatten rfl rfl ψ) =
      moduleHomRestrict a hax haz η.inv ≫ moduleHomRestrict b hbz hby η.hom := by
  have e₁ : v ≫ p ≫ κ₁ = w ≫ κ₁ := by rw [← Category.assoc, hv]
  have e₂ : v ≫ p ≫ κ₂ = w ≫ κ₂ := by rw [← Category.assoc, hv]
  have hn₁ : n ≫ w ≫ κ₁ = x := by rw [← h₁, ← Category.assoc, ha, hax]
  have hn₂ : n ≫ w ≫ κ₂ = y := by rw [← h₂, ← Category.assoc, hb, hby]
  have hn₀ : n ≫ t₀ = z := by rw [← h₁', ← Category.assoc, ha, haz]
  have hφ := (moduleHomRestrict_moduleHomFlatten rfl rfl v hv hv e₁ e₂ rfl rfl ψ).trans
    ((congrArg _ hψ).trans (Equiv.apply_symm_apply _ _))
  refine (moduleHomRestrict_moduleHomRestrict v n hm e₁ e₂ hn₁ hn₂ _).symm.trans
    ((congrArg (moduleHomRestrict n hn₁ hn₂) hφ).trans
      ((moduleHomRestrict_comp n hn₁ hn₀ hn₂ _ _).trans (congrArg₂ (· ≫ ·) ?_ ?_)))
  · exact moduleHomRestrict_moduleHomRestrict μ₁ n ha _ _ _ _ _
  · exact moduleHomRestrict_moduleHomRestrict μ₂ n hb _ _ _ _ _

include hD hc hL hQs hU hUqs sq hG in
/-- Let `X = lim D`, let `W = X ×_{D l} U`, and let `t^*F ≅ π^*G` on `W`.  For some `j`, the
isomorphisms `x^*G ≅ y^*G` for the points `x`, `y` of `U` over a point of `X` come from morphisms
`θ τ x y : x^*G ⟶ y^*G` for the points `x`, `y` of `U` over a point `τ` of `D j`, natural in the
test space. -/
private theorem exists_transition :
    ∃ (j : I) (e : j ⟶ l) (θ : ∀ {T : AlgebraicSpaces B S hS} (τ : T ⟶ D.obj j) (x y : T ⟶ U),
        τ ≫ D.map e = x ≫ s → τ ≫ D.map e = y ≫ s →
          ((modulePullback B S hS x).obj G ⟶ (modulePullback B S hS y).obj G)),
      (∀ {T T' : AlgebraicSpaces B S hS} (f : T' ⟶ T) (τ : T ⟶ D.obj j) (x y : T ⟶ U) (hx) (hy)
        (τ' : T' ⟶ D.obj j) (x' y' : T' ⟶ U) (hx') (hy') (_ : f ≫ τ = τ') (fx : f ≫ x = x')
        (fy : f ≫ y = y'), moduleHomRestrict f fx fy (θ τ x y hx hy) = θ τ' x' y' hx' hy') ∧
      ∀ {T : AlgebraicSpaces B S hS} (a b : T ⟶ W) (z : T ⟶ c.pt) (ha : a ≫ t = z) (hb : b ≫ t = z)
        (x y : T ⟶ U) (hx : a ≫ π = x) (hy : b ≫ π = y) (τ : T ⟶ D.obj j)
        (_ : z ≫ c.π.app j = τ) (hx') (hy'), θ τ x y hx' hy' =
          moduleHomRestrict a hx ha η.inv ≫ moduleHomRestrict b hb hy η.hom := by
  obtain ⟨K, κ₁, κ₂, sqK, hK, hK'⟩ := exists_isPullback s s
  obtain ⟨P, t₀, w₀, sqP, -, -⟩ := exists_isPullback (c.π.app l) (κ₁ ≫ s)
  let μ₁ : P ⟶ W := sq.lift t₀ (w₀ ≫ κ₁) (by rw [sqP.w, Category.assoc])
  let μ₂ : P ⟶ W := sq.lift t₀ (w₀ ≫ κ₂) (by rw [sqP.w, Category.assoc, sqK.w])
  obtain ⟨j, e, h⟩ := exists_moduleHomRestrict_eq_of_isPullback hD hc hL (hK hU hU (hQs l))
    (κ₁ ≫ s) (isFinitePresentationOnSite_modulePullback B S hS κ₁ G hG)
    (isFinitePresentationOnSite_modulePullback B S hS κ₂ G hG) hQs (hK' hUqs hUqs) sqP
    ((moduleHomFlatten rfl rfl).symm (moduleHomRestrict μ₁ (sq.lift_snd _ _ _) (sq.lift_fst _ _ _)
      η.inv ≫ moduleHomRestrict μ₂ (sq.lift_fst _ _ _) (sq.lift_snd _ _ _) η.hom))
  obtain ⟨Q, p₁, p₂, sqQ, -, -⟩ := exists_isPullback (D.map e) (κ₁ ≫ s)
  obtain ⟨ψ, hψ⟩ := h Q p₁ p₂ sqQ
  choose m hm₀ hm₁ hm₂ using fun {T : AlgebraicSpaces B S hS} (τ : T ⟶ D.obj j) (x y : T ⟶ U) ↦
    exists_lift_of_isPullback sqK sqQ τ x y
  refine ⟨j, e, fun τ x y hx hy ↦ moduleHomRestrict (m τ x y hx hy) (hm₁ τ x y hx hy)
    (hm₂ τ x y hx hy) (moduleHomFlatten rfl rfl ψ),
    fun f τ x y hx hy τ' x' y' hx' hy' fτ fx fy ↦ moduleHomRestrict_moduleHomRestrict _ f
      (hom_ext_of_isPullback sqK sqQ (by simp [hm₀, fτ]) (by simp [hm₁, fx])
        (by simp [hm₂, fy])) _ _ _ _ _, ?_⟩
  rintro T a b z ha hb x y hx hy _ rfl hx' hy'
  obtain ⟨n, hn₀, hn₁, hn₂⟩ := exists_lift_of_isPullback sqK sqP z x y
    (by rw [← hx', Category.assoc, c.w]) (by rw [← hy', Category.assoc, c.w])
  let v : P ⟶ Q := sqQ.lift (t₀ ≫ c.π.app j) w₀ (by rw [Category.assoc, c.w, sqP.w])
  refine moduleHomRestrict_flatten_eq η _ _ _ _ (sqQ.lift_snd _ _ _) (hψ v _ (sqQ.lift_fst _ _ _)) n
    (hom_ext_of_isPullback sqK sqQ ?_ ?_ ?_) (sq.hom_ext (by simp [μ₁, hn₀, ha])
      (by simp [μ₁, hn₁, hx])) (sq.hom_ext (by simp [μ₂, hn₀, hb]) (by simp [μ₂, hn₂, hy]))
    _ _ hx ha hy hb
  · rw [Category.assoc, sqQ.lift_fst, ← Category.assoc, hn₀, hm₀]
  · rw [Category.assoc, sqQ.lift_snd_assoc, hn₁, hm₁]
  · rw [Category.assoc, sqQ.lift_snd_assoc, hn₂, hm₂]

end Transition

/-! ### The cocycle condition on a stage -/

section Cocycle

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ AlgebraicSpaces B S hS}
  {c : Cone D}
  (hD : ∀ {i j : I} (e : i ⟶ j), IsAffineHom B S hS (D.map e).hom)
  (hc : IsLimit ((ObjectProperty.ι _).mapCone c))
  (hL : SiteContainsBaseChangeLimits B S hS (D ⋙ ObjectProperty.ι _))
  (hQc : ∀ i, IsQuasiCompactSpace B S hS (D.obj i).1)
  (hQs : ∀ i, IsAbsolutelyQuasiSeparated B S hS (D.obj i).1) {l j : I} {e : j ⟶ l}
  {U : AlgebraicSpaces B S hS} (hU : IsQuasiCompactSpace B S hS U.1) {s : U ⟶ D.obj l}
  {G : Modules.{u, u} B S hS U.1 U.2} (hG : G.IsFinitePresentationOnSite)
  {θ : ∀ {T : AlgebraicSpaces B S hS} (τ : T ⟶ D.obj j) (x y : T ⟶ U),
    τ ≫ D.map e = x ≫ s → τ ≫ D.map e = y ≫ s →
      ((modulePullback B S hS x).obj G ⟶ (modulePullback B S hS y).obj G)}
  (hθ : ∀ {T T' : AlgebraicSpaces B S hS} (f : T' ⟶ T) (τ : T ⟶ D.obj j) (x y : T ⟶ U) (hx) (hy)
    (τ' : T' ⟶ D.obj j) (x' y' : T' ⟶ U) (hx') (hy') (_ : f ≫ τ = τ') (fx : f ≫ x = x')
    (fy : f ≫ y = y'), moduleHomRestrict f fx fy (θ τ x y hx hy) = θ τ' x' y' hx' hy')

include hD hc hL hU hQs hQc hG hθ in
/-- Natural morphisms `θ τ x y : x^*G ⟶ y^*G` that are the identity for `x = y` over the points of
`X = lim D` are so over the points of some `D n`. -/
private theorem exists_transition_self
    (h : ∀ {T : AlgebraicSpaces B S hS} (z : T ⟶ c.pt) (x : T ⟶ U) (hx),
      θ (z ≫ c.π.app j) x x hx hx = 𝟙 _) :
    ∃ (n : I) (f : n ⟶ j), ∀ {T : AlgebraicSpaces B S hS} (τ : T ⟶ D.obj n) (x : T ⟶ U) (hx),
      θ (τ ≫ D.map f) x x hx hx = 𝟙 _ := by
  obtain ⟨V, a, w, sq, hV, -⟩ := exists_isPullback (D.map e) s
  obtain ⟨n, f, hf⟩ := exists_forall_modulePullback_map_eq hD hc hL (hV (hQc j) hU (hQs l)) a
    (isFinitePresentationOnSite_modulePullback B S hS w G hG)
    (isFinitePresentationOnSite_modulePullback B S hS w G hG) (x := θ a w w sq.w sq.w) (y := 𝟙 _)
    fun T z v hv ↦ (moduleHomRestrict_inj v rfl rfl).1 <| by
      rw [hθ v a w w _ _ (z ≫ c.π.app j) _ _ (by rw [hv, Category.assoc, sq.w, Category.assoc])
        (by rw [hv, Category.assoc, sq.w, Category.assoc]) hv.symm rfl rfl, h, moduleHomRestrict_id]
  refine ⟨n, f, fun τ x hx ↦ ?_⟩
  let v := sq.lift _ x hx
  have hv : v ≫ w = x := sq.lift_snd _ _ _
  have := (moduleHomRestrict_inj v hv hv).2 (hf _ τ v (sq.lift_fst _ _ _).symm)
  rwa [hθ v a w w _ _ _ _ _ hx hx (sq.lift_fst _ _ _) hv hv, moduleHomRestrict_id] at this

omit [IsCofiltered I] in
/-- The fibre product `V ×_Y V ×_Y V` of a quasi-compact algebraic space over a quasi-separated one
is quasi-compact. -/
private theorem exists_triple {V Y : AlgebraicSpaces B S hS}
    (a : V ⟶ Y) (hV : IsQuasiCompactSpace B S hS V.1)
    (hY : IsAbsolutelyQuasiSeparated B S hS Y.1) :
    ∃ (V' : AlgebraicSpaces B S hS) (y₁ y₂ y₃ : V' ⟶ V), IsQuasiCompactSpace B S hS V'.1 ∧
      y₁ ≫ a = y₃ ≫ a ∧ y₂ ≫ a = y₃ ≫ a ∧ ∀ {T : AlgebraicSpaces B S hS} (x₁ x₂ x₃ : T ⟶ V),
        x₁ ≫ a = x₂ ≫ a → x₂ ≫ a = x₃ ≫ a →
          ∃ v : T ⟶ V', v ≫ y₁ = x₁ ∧ v ≫ y₂ = x₂ ∧ v ≫ y₃ = x₃ := by
  obtain ⟨V₂, a₁, a₂, sq₂, hV₂, -⟩ := exists_isPullback a a
  obtain ⟨V₃, b₁, b₂, sq₃, hV₃, -⟩ := exists_isPullback (a₂ ≫ a) a
  refine ⟨V₃, b₁ ≫ a₁, b₁ ≫ a₂, b₂, hV₃ (hV₂ hV hV hY) hV hY, by rw [Category.assoc, sq₂.w, sq₃.w],
    by rw [Category.assoc, sq₃.w], fun x₁ x₂ x₃ h₁ h₂ ↦ ?_⟩
  let k := sq₂.lift x₁ x₂ h₁
  have hk : k ≫ a₂ = x₂ := sq₂.lift_snd _ _ _
  refine ⟨sq₃.lift k x₃ (by rw [← Category.assoc, hk, h₂]), ?_, ?_, sq₃.lift_snd _ _ _⟩
  · rw [← Category.assoc, sq₃.lift_fst, sq₂.lift_fst]
  · rw [← Category.assoc, sq₃.lift_fst, hk]

include hD hc hL hU hQs hQc hG hθ in
/-- Natural morphisms `θ τ x y : x^*G ⟶ y^*G` that satisfy the cocycle condition over the points of
`X = lim D` satisfy it over the points of some `D n`. -/
private theorem exists_transition_comp
    (h : ∀ {T : AlgebraicSpaces B S hS} (z : T ⟶ c.pt) (x y y' : T ⟶ U) (hx) (hy) (hy'),
      θ (z ≫ c.π.app j) x y hx hy ≫ θ (z ≫ c.π.app j) y y' hy hy' =
        θ (z ≫ c.π.app j) x y' hx hy') :
    ∃ (n : I) (f : n ⟶ j), ∀ {T : AlgebraicSpaces B S hS} (τ : T ⟶ D.obj n) (x y y' : T ⟶ U)
      (hx) (hy) (hy'), θ (τ ≫ D.map f) x y hx hy ≫ θ (τ ≫ D.map f) y y' hy hy' =
        θ (τ ≫ D.map f) x y' hx hy' := by
  obtain ⟨V, a, w, sq, hV, -⟩ := exists_isPullback (D.map e) s
  obtain ⟨V', y₁, y₂, y₃, hV', h₁₃, h₂₃, lift⟩ := exists_triple a (hV (hQc j) hU (hQs l)) (hQs j)
  let σ := y₃ ≫ a
  have hy {i : V' ⟶ V} (hi : i ≫ a = σ) : σ ≫ D.map e = (i ≫ w) ≫ s := by
    rw [← hi, Category.assoc, sq.w, Category.assoc]
  obtain ⟨n, f, hf⟩ := exists_forall_modulePullback_map_eq hD hc hL hV' σ
    (isFinitePresentationOnSite_modulePullback B S hS (y₁ ≫ w) G hG)
    (isFinitePresentationOnSite_modulePullback B S hS (y₃ ≫ w) G hG)
    (x := θ σ _ (y₂ ≫ w) (hy h₁₃) (hy h₂₃) ≫ θ σ _ _ (hy h₂₃) (hy rfl))
    (y := θ σ _ _ (hy h₁₃) (hy rfl)) fun T z v hv ↦ (moduleHomRestrict_inj v rfl rfl).1 <| by
      have hv' {x : V' ⟶ U} (hx : σ ≫ D.map e = x ≫ s) :
          (z ≫ c.π.app j) ≫ D.map e = (v ≫ x) ≫ s := by rw [hv, Category.assoc, hx, Category.assoc]
      rw [moduleHomRestrict_comp v rfl rfl rfl,
        hθ v σ _ _ _ _ _ _ _ (hv' (hy h₁₃)) (hv' (hy h₂₃)) hv.symm,
        hθ v σ _ _ _ _ _ _ _ (hv' (hy h₂₃)) (hv' (hy rfl)) hv.symm,
        hθ v σ _ _ _ _ _ _ _ (hv' (hy h₁₃)) (hv' (hy rfl)) hv.symm, h]
  refine ⟨n, f, fun τ x y y' hx hy hy' ↦ ?_⟩
  obtain ⟨v, hv₁, hv₂, hv₃⟩ := lift (sq.lift _ x hx) (sq.lift _ y hy) (sq.lift _ y' hy')
    (by rw [sq.lift_fst, sq.lift_fst]) (by rw [sq.lift_fst, sq.lift_fst])
  have hx₁ : v ≫ y₁ ≫ w = x := by rw [← Category.assoc, hv₁, sq.lift_snd]
  have hx₂ : v ≫ y₂ ≫ w = y := by rw [← Category.assoc, hv₂, sq.lift_snd]
  have hx₃ : v ≫ y₃ ≫ w = y' := by rw [← Category.assoc, hv₃, sq.lift_snd]
  have hv : v ≫ σ = τ ≫ D.map f := by rw [← Category.assoc, hv₃, sq.lift_fst]
  have := (moduleHomRestrict_inj v hx₁ hx₃).2 (hf _ τ v hv.symm)
  rwa [moduleHomRestrict_comp v hx₁ hx₂ hx₃, hθ v σ _ _ _ _ _ _ _ hx hy hv,
    hθ v σ _ _ _ _ _ _ _ hy hy' hv, hθ v σ _ _ _ _ _ _ _ hx hy' hv] at this

end Cocycle

/-! ### Transition morphisms with the cocycle condition -/

section TransitionCocycle

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ AlgebraicSpaces B S hS}
  {c : Cone D}
  (hD : ∀ {i j : I} (e : i ⟶ j), IsAffineHom B S hS (D.map e).hom)
  (hc : IsLimit ((ObjectProperty.ι _).mapCone c))
  (hL : SiteContainsBaseChangeLimits B S hS (D ⋙ ObjectProperty.ι _))
  (hQc : ∀ i, IsQuasiCompactSpace B S hS (D.obj i).1)
  (hQs : ∀ i, IsAbsolutelyQuasiSeparated B S hS (D.obj i).1)

omit [IsCofiltered I] in
/-- The isomorphisms `x^*G ≅ z^*F ≅ y^*G` given by `η` satisfy the cocycle condition. -/
private theorem moduleHomRestrict_inv_hom_comp {X U W T : AlgebraicSpaces B S hS} {t : W ⟶ X}
    {π : W ⟶ U} {F : Modules.{u, u} B S hS X.1 X.2} {G : Modules.{u, u} B S hS U.1 U.2}
    (η : (modulePullback B S hS t).obj F ≅ (modulePullback B S hS π).obj G) {a b b' : T ⟶ W}
    {z : T ⟶ X} {x y y' : T ⟶ U} (ha : a ≫ t = z) (hb : b ≫ t = z) (hb' : b' ≫ t = z)
    (hx : a ≫ π = x) (hy : b ≫ π = y) (hy' : b' ≫ π = y') :
    (moduleHomRestrict a hx ha η.inv ≫ moduleHomRestrict b hb hy η.hom) ≫
        moduleHomRestrict b hy hb η.inv ≫ moduleHomRestrict b' hb' hy' η.hom =
      moduleHomRestrict a hx ha η.inv ≫ moduleHomRestrict b' hb' hy' η.hom := by
  rw [Category.assoc, ← Category.assoc (moduleHomRestrict b hb hy η.hom),
    ← moduleHomRestrict_comp b hb hy hb, η.hom_inv_id, moduleHomRestrict_id, Category.id_comp]

omit [IsCofiltered I] in
/-- The points of `X ×_{D l} U` over a point `z` of `X = lim D`. -/
private theorem exists_lift_of_cone {l j : I} {e : j ⟶ l} {U W T : AlgebraicSpaces B S hS}
    {s : U ⟶ D.obj l} {t : W ⟶ c.pt} {π : W ⟶ U} (sq : IsPullback t π (c.π.app l) s) {z : T ⟶ c.pt}
    {x : T ⟶ U} (hx : (z ≫ c.π.app j) ≫ D.map e = x ≫ s) : ∃ a : T ⟶ W, a ≫ t = z ∧ a ≫ π = x :=
  ⟨sq.lift z x (by rw [← hx, Category.assoc, c.w]), sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩

include hD hc hL hQc hQs in
/-- The morphisms of `exists_transition` can be chosen to satisfy the cocycle condition and to be
the identity for `x = y`. -/
private theorem exists_transition_cocycle {l : I} {U W : AlgebraicSpaces B S hS}
    (hU : IsQuasiCompactSpace B S hS U.1) (hUqs : IsAbsolutelyQuasiSeparated B S hS U.1)
    {s : U ⟶ D.obj l} {t : W ⟶ c.pt} {π : W ⟶ U} (sq : IsPullback t π (c.π.app l) s)
    {F : Modules.{u, u} B S hS c.pt.1 c.pt.2} {G : Modules.{u, u} B S hS U.1 U.2}
    (hG : G.IsFinitePresentationOnSite)
    (η : (modulePullback B S hS t).obj F ≅ (modulePullback B S hS π).obj G) :
    ∃ (n : I) (e : n ⟶ l) (θ : ∀ {T : AlgebraicSpaces B S hS} (τ : T ⟶ D.obj n) (x y : T ⟶ U),
        τ ≫ D.map e = x ≫ s → τ ≫ D.map e = y ≫ s →
          ((modulePullback B S hS x).obj G ⟶ (modulePullback B S hS y).obj G)),
      (∀ {T T' : AlgebraicSpaces B S hS} (f : T' ⟶ T) (τ : T ⟶ D.obj n) (x y : T ⟶ U) (hx) (hy)
        (τ' : T' ⟶ D.obj n) (x' y' : T' ⟶ U) (hx') (hy') (_ : f ≫ τ = τ') (fx : f ≫ x = x')
        (fy : f ≫ y = y'), moduleHomRestrict f fx fy (θ τ x y hx hy) = θ τ' x' y' hx' hy') ∧
      (∀ {T : AlgebraicSpaces B S hS} (a b : T ⟶ W) (z : T ⟶ c.pt) (ha : a ≫ t = z) (hb : b ≫ t = z)
        (x y : T ⟶ U) (hx : a ≫ π = x) (hy : b ≫ π = y) (τ : T ⟶ D.obj n)
        (_ : z ≫ c.π.app n = τ) (hx') (hy'), θ τ x y hx' hy' =
          moduleHomRestrict a hx ha η.inv ≫ moduleHomRestrict b hb hy η.hom) ∧
      (∀ {T : AlgebraicSpaces B S hS} (τ : T ⟶ D.obj n) (x : T ⟶ U) (hx), θ τ x x hx hx = 𝟙 _) ∧
      ∀ {T : AlgebraicSpaces B S hS} (τ : T ⟶ D.obj n) (x y y' : T ⟶ U) (hx) (hy) (hy'),
        θ τ x y hx hy ≫ θ τ y y' hy hy' = θ τ x y' hx hy' := by
  obtain ⟨j, e, θ, hθ, hη⟩ := exists_transition hD hc hL hQs hU hUqs sq hG η
  obtain ⟨n₁, f₁, hid⟩ := exists_transition_self hD hc hL hQc hQs hU hG hθ fun z x hx ↦ by
    obtain ⟨a, ha, ha'⟩ := exists_lift_of_cone sq hx
    rw [hη a a z ha ha x x ha' ha' _ rfl, ← moduleHomRestrict_comp, η.inv_hom_id,
      moduleHomRestrict_id]
  obtain ⟨n₂, f₂, hcoc⟩ := exists_transition_comp hD hc hL hQc hQs hU hG hθ
    fun z x y y' hx hy hy' ↦ by
      obtain ⟨a, ha, ha'⟩ := exists_lift_of_cone sq hx
      obtain ⟨b, hb, hb'⟩ := exists_lift_of_cone sq hy
      obtain ⟨b', hb₁, hb₂⟩ := exists_lift_of_cone sq hy'
      rw [hη a b z ha hb x y ha' hb' _ rfl, hη b b' z hb hb₁ y y' hb' hb₂ _ rfl,
        hη a b' z ha hb₁ x y' ha' hb₂ _ rfl, moduleHomRestrict_inv_hom_comp]
  obtain ⟨n, g₁, g₂, hg⟩ := IsCofiltered.cospan f₁ f₂
  have hid' {T : AlgebraicSpaces B S hS} (τ : T ⟶ D.obj n) {τ' : T ⟶ D.obj j}
      (h : τ ≫ D.map (g₁ ≫ f₁) = τ') (x : T ⟶ U) (hx) : θ τ' x x hx hx = 𝟙 _ := by
    obtain rfl : (τ ≫ D.map g₁) ≫ D.map f₁ = τ' := by rw [← h, Category.assoc, ← D.map_comp]
    exact hid _ _ _
  have hcoc' {T : AlgebraicSpaces B S hS} (τ : T ⟶ D.obj n) {τ' : T ⟶ D.obj j}
      (h : τ ≫ D.map (g₁ ≫ f₁) = τ') (x y y' : T ⟶ U) (hx) (hy) (hy') :
      θ τ' x y hx hy ≫ θ τ' y y' hy hy' = θ τ' x y' hx hy' := by
    obtain rfl : (τ ≫ D.map g₂) ≫ D.map f₂ = τ' := by rw [← h, Category.assoc, ← D.map_comp, ← hg]
    exact hcoc _ _ _ _ _ _ _
  have hf {T : AlgebraicSpaces B S hS} {τ : T ⟶ D.obj n} {x : T ⟶ U}
      (h : τ ≫ D.map ((g₁ ≫ f₁) ≫ e) = x ≫ s) : (τ ≫ D.map (g₁ ≫ f₁)) ≫ D.map e = x ≫ s := by
    rw [← h, (D.map_comp (g₁ ≫ f₁) e :), Category.assoc]
  refine ⟨n, (g₁ ≫ f₁) ≫ e, fun τ x y hx hy ↦ θ (τ ≫ D.map (g₁ ≫ f₁)) x y (hf hx) (hf hy),
    fun v τ x y hx hy τ' x' y' hx' hy' h fx fy ↦ hθ v _ x y _ _ _ x' y' _ _
      (by rw [← h, Category.assoc]) fx fy, fun a b z ha hb x y hx hy τ hz _ _ ↦
      hη a b z ha hb x y hx hy _ (by rw [← hz, Category.assoc, c.w]) _ _,
    fun τ x hx ↦ hid' τ rfl x _, fun τ x y y' hx hy hy' ↦ hcoc' τ rfl x y y' _ _ _⟩

end TransitionCocycle

/-! ### The colimit of the categories of finitely presented modules -/

section Colimit

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ AlgebraicSpaces B S hS}
  {c : Cone D}
  (hD : ∀ {i j : I} (e : i ⟶ j), IsAffineHom B S hS (D.map e).hom)
  (hc : IsLimit ((ObjectProperty.ι _).mapCone c))
  (hL : SiteContainsBaseChangeLimits B S hS (D ⋙ ObjectProperty.ι _))
  (hQc : ∀ i, IsQuasiCompactSpace B S hS (D.obj i).1)
  (hQs : ∀ i, IsAbsolutelyQuasiSeparated B S hS (D.obj i).1)

include hD hc hL hQc hQs in
/-- Let `X = lim D`, let `U ⟶ D l` be an étale covering, and `W = X ×_{D l} U`.  A module `F` on `X`
whose inverse image to `W` is the inverse image of a finitely presented module on `U` is the inverse
image of a finitely presented module on some `D n`. -/
private theorem exists_iso_modulePullback_of_isPullback {l : I} {U W : AlgebraicSpaces B S hS}
    (hU : IsQuasiCompactSpace B S hS U.1) (hUqs : IsAbsolutelyQuasiSeparated B S hS U.1)
    {s : U ⟶ D.obj l} {t : W ⟶ c.pt} {π : W ⟶ U} (sq : IsPullback t π (c.π.app l) s)
    (hs : IsEtaleCovering B S hS (fun _ : Unit ↦ U.1) (fun _ ↦ s.hom))
    (ht : IsEtaleCovering B S hS (fun _ : Unit ↦ W.1) (fun _ ↦ t.hom))
    {F : Modules.{u, u} B S hS c.pt.1 c.pt.2}
    {G : Modules.{u, u} B S hS U.1 U.2} (hG : G.IsFinitePresentationOnSite)
    (η : (modulePullback B S hS t).obj F ≅ (modulePullback B S hS π).obj G) :
    ∃ (n : I) (Q : Modules.{u, u} B S hS (D.obj n).1 (D.obj n).2), Q.IsFinitePresentationOnSite ∧
      Nonempty (F ≅ (modulePullback B S hS (c.π.app n)).obj Q) := by
  obtain ⟨n, e, θ, hθ, hη, hid, hcoc⟩ :=
    exists_transition_cocycle hD hc hL hQc hQs hU hUqs sq hG η
  obtain ⟨V, g, w, sqV, -, -⟩ := exists_isPullback (D.map e) s
  obtain ⟨Q, hQ, α, hα⟩ :=
    exists_module_of_transition sqV (hs.of_isPullback sqV.flip) hG hθ hid hcoc
  let ν : W ⟶ V := sqV.lift (t ≫ c.π.app n) π (by rw [Category.assoc, c.w, sq.w])
  have hνg : ν ≫ g = t ≫ c.π.app n := sqV.lift_fst _ _ _
  have hνw : ν ≫ w = π := sqV.lift_snd _ _ _
  obtain ⟨i⟩ := nonempty_iso_of_moduleIsoRestrict_eq ht (p := 𝟙 c.pt) (p' := c.π.app n)
    (Category.comp_id t) rfl (η ≪≫ moduleIsoRestrict ν hνw hνg α)
    fun T a b r r' ha ha' hb hb' hab ↦ by
      have hag : (a ≫ ν) ≫ g = r' := by rw [Category.assoc, hνg, ha']
      have hbg : (b ≫ ν) ≫ g = r' := by rw [Category.assoc, hνg, hb']
      have haw : (a ≫ ν) ≫ w = a ≫ π := by rw [Category.assoc, hνw]
      have hbw : (b ≫ ν) ≫ w = b ≫ π := by rw [Category.assoc, hνw]
      have hr {a : T ⟶ W} (ha : a ≫ t = r) : (r ≫ c.π.app n) ≫ D.map e = (a ≫ π) ≫ s := by
        rw [← ha, Category.assoc, c.w, Category.assoc, sq.w, Category.assoc]
      have hr' : r ≫ c.π.app n = r' := by rw [← ha, Category.assoc, ha']
      exact moduleHomRestrict_trans_eq η α hνw hνg ha ha' hb hb' haw hag hbw hbg <|
        (hα hag hbg haw hbw (hr' ▸ hr ha) (hr' ▸ hr hb)).trans
          (congrArg (· ≫ _) (hη a b r ha hb _ _ rfl rfl _ hr' _ _))
  exact ⟨n, Q, hQ, ⟨((modulePullbackIdIso B S hS c.pt).app F).symm ≪≫ i⟩⟩

include hD hc hL hQc hQs in
/-- Every finitely presented module on `X = lim D` is the inverse image of a finitely presented
module on some `D n`. -/
theorem exists_iso_modulePullback (F : Modules.{u, u} B S hS c.pt.1 c.pt.2)
    (hF : F.IsFinitePresentationOnSite) :
    ∃ (n : I) (Q : Modules.{u, u} B S hS (D.obj n).1 (D.obj n).2), Q.IsFinitePresentationOnSite ∧
      Nonempty (F ≅ (modulePullback B S hS (c.π.app n)).obj Q) := by
  obtain ⟨i⟩ := IsCofiltered.nonempty (C := I)
  obtain ⟨E, cE, s, β, t, hE, ⟨hcE⟩, hs, -, -, hcov, ht, -, sq⟩ :=
    exists_affine_covering_system hD hc hL (hQc i) (.id_horiz (c.π.app i))
  obtain ⟨l, G, hG, ⟨η⟩⟩ := exists_iso_modulePullback_of_isAffine B S hS E cE hE hcE _
    (isFinitePresentationOnSite_modulePullback B S hS t F hF)
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (E.obj l)) := hE l
  have hqs : IsAbsolutelyQuasiSeparated B S hS (schemeSpace (E.obj l)).1 :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme B S hS _
      ⟨E.obj l, inferInstance, ⟨Functor.RepresentableBy.yoneda _⟩⟩
  have sq' := sq l
  rw [Category.comp_id] at sq'
  exact exists_iso_modulePullback_of_isPullback hD hc hL hQc hQs
    (isQuasiCompactSpace_yoneda_of_isAffine B S hS _ (hE l)) hqs sq'
    (hcov l (.id_horiz _) _ (Category.comp_id _)
      ((hs l).trans (Category.comp_id _))) ht
    hG η

/-- Let `X = lim X_i` be a cofiltered limit of quasi-compact and quasi-separated
algebraic spaces with affine transition morphisms, such that the limits of the affine schemes
`X_j ×_{X_i} V` in schemes lie in the site.  The category of finitely presented modules on `X` is
the colimit of those of the `X_i`:

1. two morphisms on `X_i` that agree on `X` agree on some `X_j`;
2. a morphism on `X` between modules from `X_i` comes from some `X_j`;
3. every module on `X` comes from some `X_n`. -/
@[stacks 07V7 "if the limits of the affine charts lie in the site"]
theorem finitePresentationModule_isColimit_of_isLimit (D : I ⥤ AlgebraicSpaces B S hS) (c : Cone D)
    (hD : ∀ {i j : I} (e : i ⟶ j), IsAffineHom B S hS (D.map e).hom)
    (hQc : ∀ i, IsQuasiCompactSpace B S hS (D.obj i).1)
    (hQs : ∀ i, IsAbsolutelyQuasiSeparated B S hS (D.obj i).1)
    (hc : IsLimit ((ObjectProperty.ι _).mapCone c))
    (hL : SiteContainsBaseChangeLimits B S hS (D ⋙ ObjectProperty.ι _)) :
    (∀ (i : I) (M N : Modules.{u, u} B S hS (D.obj i).1 (D.obj i).2),
      M.IsFinitePresentationOnSite → N.IsFinitePresentationOnSite → ∀ φ ψ : M ⟶ N,
        (modulePullback B S hS (c.π.app i)).map φ = (modulePullback B S hS (c.π.app i)).map ψ →
          ∃ (j : I) (e : j ⟶ i),
            (modulePullback B S hS (D.map e)).map φ = (modulePullback B S hS (D.map e)).map ψ) ∧
    (∀ (i : I) (M N : Modules.{u, u} B S hS (D.obj i).1 (D.obj i).2),
      M.IsFinitePresentationOnSite → N.IsFinitePresentationOnSite →
      ∀ φ : (modulePullback B S hS (c.π.app i)).obj M ⟶ (modulePullback B S hS (c.π.app i)).obj N,
        ∃ (j : I) (e : j ⟶ i)
          (ψ : (modulePullback B S hS (D.map e)).obj M ⟶ (modulePullback B S hS (D.map e)).obj N),
          moduleHomRestrict (c.π.app j) (c.w e) (c.w e) ψ = φ) ∧
    (∀ F : Modules.{u, u} B S hS c.pt.1 c.pt.2, F.IsFinitePresentationOnSite →
        ∃ (n : I) (Q : Modules.{u, u} B S hS (D.obj n).1 (D.obj n).2),
          Q.IsFinitePresentationOnSite ∧
            Nonempty (F ≅ (modulePullback B S hS (c.π.app n)).obj Q)) := by
  refine ⟨fun i M N hM hN φ ψ h ↦ ?_, fun i M N hM hN φ ↦ ?_,
    exists_iso_modulePullback hD hc hL hQc hQs⟩
  · obtain ⟨j, e, he⟩ := exists_forall_modulePullback_map_eq hD hc hL (hQc i) (𝟙 _) hM hN
      (x := φ) (y := ψ) fun T τ w hw ↦ by
        rw [Category.comp_id] at hw
        rw [← modulePullback_map_map_eq_iff τ _ hw, h]
    exact ⟨j, e, he _ (𝟙 _) _ (by simp)⟩
  · obtain ⟨j, e, h⟩ := exists_moduleHomRestrict_eq_of_isPullback hD hc hL (hQc i) (𝟙 _) hM hN
      hQs (hQs i) (.id_horiz (c.π.app i)) φ
    obtain ⟨ψ, hψ⟩ := h _ (𝟙 _) (D.map e) (.id_horiz _)
    exact ⟨j, e, ψ, hψ _ _ (by simp)⟩

end Colimit

end AlgebraicGeometry.Space

end
