/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedAffineDerivedBaseChangeCompExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit

/-!
# Pullbacks of the structure sheaf and composition of morphisms of ringed topoi

For a morphism $f$ of ringed topoi, $\mathcal O \cong f^*\mathcal O$. These isomorphisms are
compatible with the isomorphisms $f^*g^* \cong (gf)^*$.

## Main results

* `AlgebraicGeometry.RingedToposHom.pullbackModulesObjUnitIso_hom_comp_leftAdjointCompIso`: this
  compatibility.
* `CategoryTheory.Adjunction.unit_comp_leftAdjointCompIso`: its general form for adjunctions.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w' w'' v u v' u' v'' u''

namespace MorphismOfTopoi

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
  {D' : Type u''} [Category.{v''} D'] {K' : GrothendieckTopology D'}

/-- Let $\tau \colon g_{1*} \to g_{2*}$ be a natural transformation of the direct images of two
morphisms of topoi. A global section of $g_{1*}E$ and its image under $\tau$ correspond to the same
global section of $E$. -/
theorem pushforwardTerminalHomEquiv_comp_app
    (g₁ g₂ : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))
    (τ : g₁.pushforward ⟶ g₂.pushforward) (E : Sheaf J (Type w))
    (c : ⊤_ (Sheaf K (Type w')) ⟶ g₁.pushforward.obj E) :
    g₂.pushforwardTerminalHomEquiv E (c ≫ τ.app E) = g₁.pushforwardTerminalHomEquiv E c := by
  obtain ⟨σ, rfl⟩ := (conjugateEquiv g₁.adj g₂.adj).surjective τ
  have h : (g₂.adj.homEquiv _ E).symm (c ≫ (conjugateEquiv g₁.adj g₂.adj σ).app E) =
      σ.app _ ≫ (g₁.adj.homEquiv _ E).symm c := by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp,
      Category.assoc, conjugateEquiv_counit, NatTrans.naturality_assoc]
  have hT : IsTerminal (g₁.inverseImage.obj (⊤_ (Sheaf K (Type w')))) :=
    terminalIsTerminal.ofIso (inverseImageTerminalIso g₁).symm
  change (inverseImageTerminalIso g₂).inv ≫ (g₂.adj.homEquiv _ E).symm (c ≫ _) =
    (inverseImageTerminalIso g₁).inv ≫ (g₁.adj.homEquiv _ E).symm c
  rw [h, ← Category.assoc, hT.hom_ext ((inverseImageTerminalIso g₂).inv ≫ σ.app _)
    (inverseImageTerminalIso g₁).inv]

/-- For a composite $g \circ f$ of morphisms of topoi, the identification of the global sections of
$g_*f_*E$ with those of $E$ is the composite of the identifications for $g$ and $f$. -/
theorem comp_pushforwardTerminalHomEquiv
    (g : MorphismOfTopoi (Sheaf K (Type w')) (Sheaf K' (Type w'')))
    (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w'))) (E : Sheaf J (Type w))
    (c : ⊤_ (Sheaf K' (Type w'')) ⟶ g.pushforward.obj (f.pushforward.obj E)) :
    (g.comp f).pushforwardTerminalHomEquiv E c =
      f.pushforwardTerminalHomEquiv E (g.pushforwardTerminalHomEquiv _ c) := by
  have hT : IsTerminal (f.inverseImage.obj (g.inverseImage.obj (⊤_ (Sheaf K' (Type w''))))) :=
    terminalIsTerminal.ofIso (f.inverseImage.mapIso (inverseImageTerminalIso g) ≪≫
      inverseImageTerminalIso f).symm
  change (inverseImageTerminalIso (g.comp f)).inv ≫ ((g.adj.comp f.adj).homEquiv _ E).symm c =
    (inverseImageTerminalIso f).inv ≫ (f.adj.homEquiv _ E).symm
      ((inverseImageTerminalIso g).inv ≫ (g.adj.homEquiv _ _).symm c)
  rw [Adjunction.comp_homEquiv, Equiv.symm_trans_apply,
    Adjunction.homEquiv_naturality_left_symm, ← Category.assoc]
  congr 1
  exact hT.hom_ext _ _

end MorphismOfTopoi

namespace CategoryTheory.Adjunction

variable {C₀ C₁ C₂ : Type*} [Category* C₀] [Category* C₁] [Category* C₂]
  {L₁ : C₀ ⥤ C₁} {R₁ : C₁ ⥤ C₀} (adj₁ : L₁ ⊣ R₁) {L₂ : C₁ ⥤ C₂} {R₂ : C₂ ⥤ C₁}
  (adj₂ : L₂ ⊣ R₂) {L : C₀ ⥤ C₂} {R : C₂ ⥤ C₀} (adj : L ⊣ R) (e : R₂ ⋙ R₁ ≅ R)

/-- For adjunctions $L_1 \dashv R_1$, $L_2 \dashv R_2$ and $L \dashv R$ with $R_1R_2 \cong R$, the
adjoint of a morphism $LX \to Y$ is that of $L_2L_1X \cong LX \to Y$ under the two adjunctions. -/
theorem homEquiv_eq_leftAdjointCompIso {X : C₀} {Y : C₂} (q : L.obj X ⟶ Y) :
    adj.homEquiv X Y q = adj₁.homEquiv X _ (adj₂.homEquiv _ Y
      ((leftAdjointCompIso adj₁ adj₂ adj e).hom.app X ≫ q)) ≫ e.hom.app Y := by
  rw [← Equiv.eq_symm_apply]
  have h₂ : (leftAdjointCompIso adj₁ adj₂ adj e).inv.app X ≫
      ((adj₁.comp adj₂).homEquiv X Y).symm (adj₁.homEquiv X _ (adj₂.homEquiv _ Y
        ((leftAdjointCompIso adj₁ adj₂ adj e).hom.app X ≫ q))) =
      (adj.homEquiv X Y).symm (adj₁.homEquiv X _ (adj₂.homEquiv _ Y
        ((leftAdjointCompIso adj₁ adj₂ adj e).hom.app X ≫ q)) ≫
        (conjugateEquiv (adj₁.comp adj₂) adj (leftAdjointCompIso adj₁ adj₂ adj e).inv).app Y) := by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp,
      Category.assoc, conjugateEquiv_counit]
    exact (NatTrans.naturality_assoc _ _ _).symm
  rw [conjugateEquiv_leftAdjointCompIso_inv] at h₂
  rw [← h₂, comp_homEquiv, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Iso.inv_hom_id_app_assoc]

/-- Let $L_1 \dashv R_1$, $L_2 \dashv R_2$ and $L \dashv R$ be adjunctions with $R_1R_2 \cong R$.
Morphisms $u_1 \to L_1u_0$, $u_2 \to L_2u_1$ and $u_2 \to Lu_0$ defined by compatible bijections
$\operatorname{Hom}(u_0, R_1N) \cong \operatorname{Hom}(u_1, N)$ and so on satisfy that the third is
the composite of the first two. -/
theorem unit_comp_leftAdjointCompIso {u₀ : C₀} {u₁ : C₁} {u₂ : C₂}
    (Θ₁ : ∀ N : C₁, (u₀ ⟶ R₁.obj N) ≃ (u₁ ⟶ N)) (Θ₂ : ∀ N : C₂, (u₁ ⟶ R₂.obj N) ≃ (u₂ ⟶ N))
    (Θ : ∀ N : C₂, (u₀ ⟶ R.obj N) ≃ (u₂ ⟶ N))
    (μ₁ : u₁ ⟶ L₁.obj u₀) (μ₂ : u₂ ⟶ L₂.obj u₁) (μ : u₂ ⟶ L.obj u₀)
    (hμ₁ : ∀ {N} (q : L₁.obj u₀ ⟶ N), μ₁ ≫ q = Θ₁ N (adj₁.homEquiv _ _ q))
    (hμ₂ : ∀ {N} (q : L₂.obj u₁ ⟶ N), μ₂ ≫ q = Θ₂ N (adj₂.homEquiv _ _ q))
    (hμ : ∀ {N} (q : L.obj u₀ ⟶ N), μ ≫ q = Θ N (adj.homEquiv _ _ q))
    (htrans : ∀ N (x : u₀ ⟶ R₁.obj (R₂.obj N)),
      Θ N (x ≫ e.hom.app N) = Θ₂ N (Θ₁ (R₂.obj N) x)) :
    μ = μ₂ ≫ L₂.map μ₁ ≫ (leftAdjointCompIso adj₁ adj₂ adj e).hom.app u₀ := by
  have h := homEquiv_eq_leftAdjointCompIso adj₁ adj₂ adj e (𝟙 (L.obj u₀))
  rw [Category.comp_id] at h
  rw [hμ₂, adj₂.homEquiv_naturality_left, hμ₁, ← htrans, ← h, ← hμ, Category.comp_id]

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.RingedToposHom

open DCAG.Sheaves.RingedToposModules CategoryTheory.Sheaf

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  {Z : RingedTopos.{v'', u'', w''}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w''} RingCat.{w''})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [Z.J.HasSheafCompose (forget RingCat.{w''})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w''})]

/-- For a morphism $f$ of ringed topoi and a module $N$, the bijection of
$\operatorname{Hom}(\mathcal O, f_*N)$ with $\operatorname{Hom}(\mathcal O, N)$. -/
def unitPushforwardHomEquiv (f : RingedToposHom X Y)
    (N : SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O))) :
    (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J) Y.O)) ⟶
      (pushforwardModules f).obj N) ≃
      (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O)) ⟶ N) :=
  (unitTerminalHomEquiv _ _).trans
    ((f.toToposHom.pushforwardTerminalHomEquiv _).trans (unitTerminalHomEquiv _ N).symm)

/-- The bijection of $\operatorname{Hom}(\mathcal O, f_*N)$ with $\operatorname{Hom}(\mathcal O, N)$
is that of the global sections. -/
theorem unitPushforwardHomEquiv_apply (f : RingedToposHom X Y)
    (N : SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O)))
    (x : SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J) Y.O)) ⟶
      (pushforwardModules f).obj N) :
    unitPushforwardHomEquiv f N x = (unitTerminalHomEquiv _ N).symm
      (f.toToposHom.pushforwardTerminalHomEquiv _ (unitTerminalHomEquiv _ _ x)) :=
  rfl

variable [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The composite of $\mathcal O \cong f^*\mathcal O$ with $q \colon f^*\mathcal O \to N$
corresponds to the adjoint $\mathcal O \to f_*N$ of $q$. -/
theorem pullbackModulesObjUnitIso_hom_comp_eq (f : RingedToposHom X Y)
    {N : SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O))}
    (q : (f.toModulesHom.pullbackModules).obj
      (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J) Y.O))) ⟶ N) :
    (pullbackModulesObjUnitIso f.toModulesHom).hom ≫ q =
      unitPushforwardHomEquiv f N ((pullbackAdjPushforwardModules f).homEquiv _ _ q) := by
  have h : (pullbackAdjPushforwardModules f).homEquiv _ N q =
      (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules f.toModulesHom).homEquiv
        _ N q ≫ (f.toModulesPushforwardIsoApp N).hom :=
    Adjunction.homEquiv_ofNatIsoRight_apply _ _ _
  refine (pullbackModulesObjUnitIso_hom_comp f.toModulesHom N q).trans ?_
  have h' : (moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J) Y.O))).map
      (f.toModulesPushforwardIsoApp N).hom =
        𝟙 (f.toToposHom.pushforward.obj
          (moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O)) N)) :=
    moduleSheafFunctor_map_ofSheafHom _ _ _
  rw [h, unitPushforwardHomEquiv_apply, unitTerminalHomEquiv_comp, h']
  exact congrArg (fun c ↦ (unitTerminalHomEquiv _ N).symm
    (f.toToposHom.pushforwardTerminalHomEquiv _ c)) (Category.comp_id _).symm

variable [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]

omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- The bijection of $\operatorname{Hom}(\mathcal O, h_*N)$ with $\operatorname{Hom}(\mathcal O, N)$
is the composite of those for $g$ and $f$, for an isomorphism $g_*f_* \cong h_*$ of direct images of
modules which comes from the direct images of sheaves of sets. -/
theorem unitPushforwardHomEquiv_comp (f : RingedToposHom X Y) (g : RingedToposHom Y Z)
    (h : RingedToposHom X Z)
    (π : pushforwardModules f ⋙ pushforwardModules g ≅ pushforwardModules h)
    (τ : (g.toToposHom.comp f.toToposHom).pushforward ⟶ h.toToposHom.pushforward)
    (hπ : ∀ N, (moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Z.J) Z.O))).map
      (π.hom.app N) =
      τ.app ((moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O))).obj N))
    (N : SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O)))
    (x : SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Z.J) Z.O)) ⟶
      (pushforwardModules g).obj ((pushforwardModules f).obj N)) :
    unitPushforwardHomEquiv h N (x ≫ π.hom.app N) =
      unitPushforwardHomEquiv f N (unitPushforwardHomEquiv g _ x) := by
  rw [unitPushforwardHomEquiv_apply, unitPushforwardHomEquiv_apply, unitPushforwardHomEquiv_apply,
    Equiv.apply_symm_apply, unitTerminalHomEquiv_comp, hπ]
  exact congrArg (unitTerminalHomEquiv _ N).symm
    ((MorphismOfTopoi.pushforwardTerminalHomEquiv_comp_app _ _ τ _ _).trans
      (MorphismOfTopoi.comp_pushforwardTerminalHomEquiv _ _ _ _))

/-- The isomorphism $\mathcal O \cong h^*\mathcal O$ is the composite $\mathcal O \cong f^*\mathcal
O \cong f^*g^*\mathcal O \cong h^*\mathcal O$, for an isomorphism $g_*f_* \cong h_*$ of direct
images of modules which comes from the direct images of sheaves of sets. -/
theorem pullbackModulesObjUnitIso_hom_comp_leftAdjointCompIso (f : RingedToposHom X Y)
    (g : RingedToposHom Y Z) (h : RingedToposHom X Z)
    (π : pushforwardModules f ⋙ pushforwardModules g ≅ pushforwardModules h)
    (τ : (g.toToposHom.comp f.toToposHom).pushforward ⟶ h.toToposHom.pushforward)
    (hπ : ∀ N, (moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Z.J) Z.O))).map
      (π.hom.app N) =
      τ.app ((moduleSheafFunctor
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O))).obj N)) :
    (pullbackModulesObjUnitIso h.toModulesHom).hom =
      (pullbackModulesObjUnitIso f.toModulesHom).hom ≫
        (f.toModulesHom.pullbackModules).map (pullbackModulesObjUnitIso g.toModulesHom).hom ≫
        (Adjunction.leftAdjointCompIso (pullbackAdjPushforwardModules g)
          (pullbackAdjPushforwardModules f) (pullbackAdjPushforwardModules h) π).hom.app _ :=
  Adjunction.unit_comp_leftAdjointCompIso _ _ _ π (fun N ↦ unitPushforwardHomEquiv g N)
    (fun N ↦ unitPushforwardHomEquiv f N) (fun N ↦ unitPushforwardHomEquiv h N) _ _ _
    (pullbackModulesObjUnitIso_hom_comp_eq g) (pullbackModulesObjUnitIso_hom_comp_eq f)
    (pullbackModulesObjUnitIso_hom_comp_eq h) (unitPushforwardHomEquiv_comp f g h π τ hπ)

/-- The same for an isomorphism $f^*g^* \cong h^*$ which is equal to the adjoint of $g_*f_* \cong
h_*$. -/
theorem pullbackModulesObjUnitIso_hom_comp_of_eq (f : RingedToposHom X Y)
    (g : RingedToposHom Y Z) (h : RingedToposHom X Z)
    (π : pushforwardModules f ⋙ pushforwardModules g ≅ pushforwardModules h)
    (τ : (g.toToposHom.comp f.toToposHom).pushforward ⟶ h.toToposHom.pushforward)
    (hπ : ∀ N, (moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Z.J) Z.O))).map
      (π.hom.app N) =
      τ.app ((moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O))).obj N))
    (κ : g.toModulesHom.pullbackModules ⋙ f.toModulesHom.pullbackModules ≅
      h.toModulesHom.pullbackModules)
    (hκ : κ = Adjunction.leftAdjointCompIso (pullbackAdjPushforwardModules g)
          (pullbackAdjPushforwardModules f) (pullbackAdjPushforwardModules h) π) :
    (pullbackModulesObjUnitIso h.toModulesHom).hom =
      (pullbackModulesObjUnitIso f.toModulesHom).hom ≫
        (f.toModulesHom.pullbackModules).map (pullbackModulesObjUnitIso g.toModulesHom).hom ≫
        κ.hom.app _ := by
  subst hκ
  exact pullbackModulesObjUnitIso_hom_comp_leftAdjointCompIso f g h π τ hπ

end AlgebraicGeometry.RingedToposHom

