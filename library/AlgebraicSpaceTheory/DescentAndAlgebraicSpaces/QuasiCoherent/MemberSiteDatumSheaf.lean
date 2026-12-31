/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/MemberSiteDatumSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.EtaleCanonicalDescent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteDiagonal

/-!
# The sheaf of modules of a descent datum

Let `D` be a descent datum of quasi-coherent modules `Fᵢ` for étale morphisms `fᵢ : Yᵢ ⟶ X`. The
site of the charts of the `fᵢ` has as objects the pairs of an index `i` and an étale chart `V` of
`Yᵢ`.

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.DescentDatum.isoMk`: an isomorphism of descent data
  from isomorphisms of the modules.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberSheafOfLaws`: the sheaf of modules on the
  site given by linear and functorial maps.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.isSheaf_memberDatumAbFunctor`: the presheaf of a
  descent datum is a sheaf.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.isSemilinearFunctorial_memberDatumAb`: its
  restriction maps are linear.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

/-- A morphism of modules maps an element that is a multiple to the multiple of the value. -/
theorem val_app_apply_smul {R₁ : Type u} [Ring R₁] {P Q : ModuleCat.{u} R₁} (T : P ⟶ Q)
    (r : R₁) (z x : P) (hz : z = r • x) : T z = r • T x := by
  subst hz
  exact map_smul _ r x

/-- A map with the values of a semilinear map is semilinear. -/
theorem smul_eq_of_eq_hom {R₀ R₁ : Type u} [Ring R₀] [Ring R₁] (φ : R₀ →+* R₁)
    {M : ModuleCat.{u} R₀} {N : ModuleCat.{u} R₁}
    (A : M ⟶ (ModuleCat.restrictScalars φ).obj N) (F : ↥M → ↥N) (r : R₀) (m : ↥M)
    (hF₁ : F (r • m) = ModuleCat.Hom.hom A (r • m))
    (hF₂ : F m = ModuleCat.Hom.hom A m) :
    F (r • m) = φ r • F m :=
  hF₁.trans ((map_smul (ModuleCat.Hom.hom A) r m).trans
    (congrArg (fun y ↦ φ r • y) hF₂.symm))

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

/-- A commutative square with two isomorphisms gives one with their inverses. -/
theorem inv_naturality {C : Type*} [Category C] {W₁ W₂ Z₁ Z₂ : C} (a₁ : W₁ ≅ W₂) (a₂ : Z₁ ≅ Z₂)
    (d : W₁ ⟶ Z₁) (e : W₂ ⟶ Z₂) (h : a₁.hom ≫ e = d ≫ a₂.hom) :
    a₁.inv ≫ d = e ≫ a₂.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact h.symm

/-- Isomorphisms of the modules of two descent data that commute with the transition isomorphisms
give an isomorphism of descent data. -/
def DescentDatum.isoMk {D E : DescentDatum B S hS Yi f} (θ : ∀ i, D.F i ≅ E.F i)
    (hθ : ∀ i j, (modulePullback B S hS (pairFst B S hS Yi f i j)).map (θ i).hom ≫
        (E.transition i j).hom =
      (D.transition i j).hom ≫
        (modulePullback B S hS (pairSnd B S hS Yi f i j)).map (θ j).hom) :
    D ≅ E where
  hom := DescentDatum.Hom.mk (fun i ↦ (θ i).hom) hθ
  inv := DescentDatum.Hom.mk (fun i ↦ (θ i).inv) fun i j ↦
    inv_naturality ((modulePullback B S hS (pairFst B S hS Yi f i j)).mapIso (θ i))
      ((modulePullback B S hS (pairSnd B S hS Yi f i j)).mapIso (θ j))
      (D.transition i j).hom (E.transition i j).hom (hθ i j)
  hom_inv_id := DescentDatum.Hom.ext fun i ↦ (θ i).hom_inv_id
  inv_hom_id := DescentDatum.Hom.ext fun i ↦ (θ i).inv_hom_id

/-- The components of `DescentDatum.isoMk`. -/
@[simp]
theorem DescentDatum.isoMk_hom_app {D E : DescentDatum B S hS Yi f} (θ : ∀ i, D.F i ≅ E.F i)
    (hθ : ∀ i j, (modulePullback B S hS (pairFst B S hS Yi f i j)).map (θ i).hom ≫
        (E.transition i j).hom =
      (D.transition i j).hom ≫
        (modulePullback B S hS (pairSnd B S hS Yi f i j)).map (θ j).hom) (i : I) :
    (DescentDatum.isoMk B S hS Yi f θ hθ).hom.app i = (θ i).hom :=
  rfl

/-- A descent datum is effective if its modules are isomorphic to the pullbacks of a quasi-coherent
module, compatibly with the transition isomorphisms. -/
theorem isEtaleEffective_of_forall_iso (D : DescentDatum B S hS Yi f)
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite)
    (θ : ∀ i, D.F i ≅ (etaleCanonicalDescentDatum B S hS Yi f hf M hM).F i)
    (hθ : ∀ i j, (modulePullback B S hS (pairFst B S hS Yi f i j)).map (θ i).hom ≫
        ((etaleCanonicalDescentDatum B S hS Yi f hf M hM).transition i j).hom =
      (D.transition i j).hom ≫
        (modulePullback B S hS (pairSnd B S hS Yi f i j)).map (θ j).hom) :
    IsEtaleEffective B S hS Yi f hf D :=
  ⟨M, hM, ⟨DescentDatum.isoMk B S hS Yi f θ hθ⟩⟩

section CoverDense

variable [(memberFunctor B S hS Yi f hf).IsCoverDense (SmallEtale.topology B S hS X.1)]

/-- The maps of a family over the objects of the site are semilinear over the restriction maps of
the structure sheaf. -/
structure IsSemilinearFunctorial
    (obj : ∀ p : (MemberSite B S hS Yi f hf)ᵒᵖ,
      ModuleCat.{u} ((memberRing B S hS Yi f hf).obj.obj p))
    (Fn : ∀ p q : (MemberSite B S hS Yi f hf)ᵒᵖ, (p ⟶ q) → (↥(obj p) → ↥(obj q))) : Prop where
  /-- Each restriction map is semilinear over the restriction map of the structure sheaf. -/
  map_smul : ∀ (p q : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q)
    (r : (memberRing B S hS Yi f hf).obj.obj p) (m : ↥(obj p)),
    Fn p q g (r • m) = ((memberRing B S hS Yi f hf).obj.map g).hom r • Fn p q g m

/-- The presheaf of modules given by semilinear and functorial maps. -/
def memberModOfLaws
    {obj : ∀ p : (MemberSite B S hS Yi f hf)ᵒᵖ,
      ModuleCat.{u} ((memberRing B S hS Yi f hf).obj.obj p)}
    {Fn : ∀ p q : (MemberSite B S hS Yi f hf)ᵒᵖ, (p ⟶ q) → (↥(obj p) → ↥(obj q))}
    (hL : IsAdditiveFunctorial B S hS Yi f hf (fun p ↦ ↥(obj p)) (fun _ ↦ inferInstance) Fn)
    (hM : IsSemilinearFunctorial B S hS Yi f hf obj Fn) :
    PresheafOfModules.{u} (memberRing B S hS Yi f hf).obj :=
  @PresheafOfModules.ofPresheaf _ _ _ (memberFunctorOfLaws B S hS Yi f hf hL)
    (fun p ↦ inferInstanceAs (Module ((memberRing B S hS Yi f hf).obj.obj p) ↥(obj p)))
    fun {p q} g r m ↦ hM.map_smul p q g r m

/-- The sheaf of modules given by semilinear and functorial maps whose presheaf of abelian groups
is a sheaf. -/
def memberSheafOfLaws
    {obj : ∀ p : (MemberSite B S hS Yi f hf)ᵒᵖ,
      ModuleCat.{u} ((memberRing B S hS Yi f hf).obj.obj p)}
    {Fn : ∀ p q : (MemberSite B S hS Yi f hf)ᵒᵖ, (p ⟶ q) → (↥(obj p) → ↥(obj q))}
    (hL : IsAdditiveFunctorial B S hS Yi f hf (fun p ↦ ↥(obj p)) (fun _ ↦ inferInstance) Fn)
    (hM : IsSemilinearFunctorial B S hS Yi f hf obj Fn)
    (hsh : Presheaf.IsSheaf (memberTopology B S hS Yi f hf)
      (memberFunctorOfLaws B S hS Yi f hf hL)) :
    SheafOfModules.{u} (memberRing B S hS Yi f hf) where
  val := memberModOfLaws B S hS Yi f hf hL hM
  isSheaf := hsh

variable (D : DescentDatum B S hS Yi f)

/-- The restriction maps of a descent datum are semilinear. -/
theorem isSemilinearFunctorial_memberDatumAb :
    IsSemilinearFunctorial B S hS Yi f hf (memberDatumObj B S hS Yi f hf D)
      (fun p q g m ↦ (memberDatumAbTransHom B S hS Yi f hf D p q g).val.app
        (Opposite.op (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2))
        (memberDatumAbRestrFn B S hS Yi f hf D p q g m)) where
  map_smul p q g r m :=
    val_app_apply_smul _ (((memberRing B S hS Yi f hf).obj.map g).hom r) _ _
      (smul_eq_of_eq_hom ((memberRing B S hS Yi f hf).obj.map g).hom _
        (memberDatumAbRestrFn B S hS Yi f hf D p q g) r m
        (memberDatumAbRestrFn_apply_of_eq B S hS Yi f hf D p q g (r • m) (r • m) rfl)
        (memberDatumAbRestrFn_apply_of_eq B S hS Yi f hf D p q g m m rfl))

/-- The presheaf of abelian groups of a descent datum is a sheaf. -/
theorem isSheaf_memberDatumAbFunctor :
    Presheaf.IsSheaf (memberTopology B S hS Yi f hf)
      (memberFunctorOfLaws B S hS Yi f hf
          (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)) :=
  isSheaf_of_forall_memberDiagHom B S hS Yi f hf (memberFunctorOfLaws B S hS Yi f hf
      (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D))
    (fun i ↦ (D.F i).val.presheaf) (fun i ↦ (D.F i).isSheaf) (fun _ _ ↦ rfl)
    fun _ _ _ a ↦ heq_of_eq (memberDatumAbFunctor_map_memberDiagHom_eq B S hS Yi f hf D a)

end CoverDense

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
