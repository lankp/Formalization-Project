/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ExternalTensorPullback/ComparisonSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso

/-!
# Sections of the pullback of an external tensor product

Local sections `x` of `ℱ` and `y` of `𝒢` give a section `x ⊠ y` of `ℱ ⊠ 𝒢`. The isomorphisms of
pullbacks and tensor products take pullbacks and tensors of sections to such.

## Main definitions

* `DCAG.ExternalTensorPullback.modulesPullbackUnit`: the pullback of a section.
* `DCAG.ExternalTensorPullback.externalTensorSection`: the section `x ⊠ y`.

## Main results

* `DCAG.ExternalTensorPullback.schemePullbackTensorIso_hom_modulesPullbackUnit`: the isomorphism
  `g^* (𝒜 ⊗ ℬ) ≅ g^* 𝒜 ⊗ g^* ℬ` takes the pullback of `x ⊗ y` to the tensor of the pullbacks.
* `DCAG.ExternalTensorPullback.externalTensorProductPullbackLiftIso_hom_externalTensorSection`: the
  isomorphism `(j, j')^* (ℱ ⊠ 𝒢) ≅ j^* ℱ ⊗ j'^* 𝒢` takes the pullback of `x ⊠ y` to `j^* x ⊗ j'^*
  y`.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0G45](https://stacks.math.columbia.edu/tag/0G45)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct

universe u

namespace DCAG.ExternalTensorPullback

open DCAG.SheafOfModules.TensorStalkRingedSpace

/-- The pullback of a section `s` of `ℱ` over `U` to a section of `g^* ℱ` over `g⁻¹U`. -/
def modulesPullbackUnit {X Y : Scheme.{u}} (g : X ⟶ Y) (F : Y.Modules) (U : Y.Opens)
    (s : Γ(F, U)) : Γ((Scheme.Modules.pullback g).obj F, g ⁻¹ᵁ U) :=
  Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F) U s

/-- The isomorphism `g^* (𝒜 ⊗ ℬ) ≅ g^* 𝒜 ⊗ g^* ℬ` takes the pullback of `x ⊗ y` to the tensor of the
pullbacks of `x` and `y`. -/
theorem schemePullbackTensorIso_hom_modulesPullbackUnit {X Y : Scheme.{u}} (g : X ⟶ Y)
    (A B : Y.Modules) (U : Y.Opens) (x : Γ(A, U)) (y : Γ(B, U)) :
    Scheme.Modules.Hom.app (schemePullbackTensorIso g A B).hom (g ⁻¹ᵁ U)
        (modulesPullbackUnit g
          ((((DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨(Y.toRingedSpace).presheaf, (Y.toRingedSpace).IsSheaf⟩).obj (A)).obj (B))) U
          (toTensorSheafSection Y.toRingedSpace A B (Opposite.op U) (x ⊗ₜ y)))
      = toTensorSheafSection X.toRingedSpace ((Scheme.Modules.pullback g).obj A)
          ((Scheme.Modules.pullback g).obj B) (Opposite.op (g ⁻¹ᵁ U))
          (modulesPullbackUnit g A U x ⊗ₜ modulesPullbackUnit g B U y) :=
  DCAG.RingedSpace.comparison_pullbackUnit_unit_tmul g.toLRSHom.toShHom A B
    (Opposite.op U) x y

/-- The isomorphism `𝒜 ⊗ ℬ ≅ 𝒜' ⊗ ℬ'` takes `x ⊗ y` to the tensor of the images. -/
theorem tensorSheafMapIso_hom_toTensorSheafSection {X : Scheme.{u}} {A A' B B' : X.Modules}
    (eA : A ≅ A') (eB : B ≅ B') (U : X.Opens) (x : Γ(A, U)) (y : Γ(B, U)) :
    Scheme.Modules.Hom.app (tensorSheafMapIso eA eB).hom U
        (toTensorSheafSection X.toRingedSpace A B (Opposite.op U) (x ⊗ₜ y))
      = toTensorSheafSection X.toRingedSpace A' B' (Opposite.op U)
          (Scheme.Modules.Hom.app eA.hom U x ⊗ₜ Scheme.Modules.Hom.app eB.hom U y) :=
  DCAG.RingedSpace.tensorSheaf_map_unit_tmul X.toRingedSpace eA.hom eB.hom (Opposite.op U) x y

/-- The isomorphism `(g ≫ h)^* ℳ ≅ g^* h^* ℳ` takes the pullback of a section to its successive
pullbacks. -/
theorem modulesPullbackUnit_pullbackComp_inv {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z)
    (M : Z.Modules) (U : Z.Opens) (s : Γ(M, U)) :
    Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp g h).inv.app M) ((g ≫ h) ⁻¹ᵁ U)
        (modulesPullbackUnit (g ≫ h) M U s)
      = modulesPullbackUnit g ((Scheme.Modules.pullback h).obj M) (h ⁻¹ᵁ U)
          (modulesPullbackUnit h M U s) := by
  have h1 := CategoryTheory.unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction h).comp
      (Scheme.Modules.pullbackPushforwardAdjunction g))
    (Scheme.Modules.pullbackPushforwardAdjunction (g ≫ h))
    (Scheme.Modules.pullbackComp g h).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h1
  have h2 := congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U s) h1
  simp only [Scheme.Modules.Hom.comp_app, Adjunction.comp_unit_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforward_map_app] at h2
  exact h2.symm

/-- The isomorphism `g^* h^* ℳ ≅ (g ≫ h)^* ℳ` takes the successive pullbacks of a section to its
pullback. -/
theorem modulesPullbackUnit_pullbackComp_hom {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z)
    (M : Z.Modules) (U : Z.Opens) (s : Γ(M, U)) :
    Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp g h).hom.app M) ((g ≫ h) ⁻¹ᵁ U)
        (modulesPullbackUnit g ((Scheme.Modules.pullback h).obj M) (h ⁻¹ᵁ U)
          (modulesPullbackUnit h M U s))
      = modulesPullbackUnit (g ≫ h) M U s := by
  have key : Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp g h).inv.app M)
        ((g ≫ h) ⁻¹ᵁ U) ≫
      Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp g h).hom.app M)
        ((g ≫ h) ⁻¹ᵁ U) = CategoryStruct.id _ := by
    rw [← Scheme.Modules.Hom.comp_app, ← NatTrans.comp_app,
      (Scheme.Modules.pullbackComp g h).inv_hom_id]
    rfl
  have h3 : ∀ z : Γ((Scheme.Modules.pullback (g ≫ h)).obj M, (g ≫ h) ⁻¹ᵁ U),
      Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp g h).hom.app M) ((g ≫ h) ⁻¹ᵁ U)
          (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp g h).inv.app M)
            ((g ≫ h) ⁻¹ᵁ U) z) = z :=
    fun z ↦ congrArg (fun φ : Γ((Scheme.Modules.pullback (g ≫ h)).obj M, (g ≫ h) ⁻¹ᵁ U) ⟶
      Γ((Scheme.Modules.pullback (g ≫ h)).obj M, (g ≫ h) ⁻¹ᵁ U) ↦ φ z) key
  exact Eq.trans (congrArg
      (fun z ↦ Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp g h).hom.app M)
        ((g ≫ h) ⁻¹ᵁ U) z)
      (modulesPullbackUnit_pullbackComp_inv g h M U s).symm)
    (h3 (modulesPullbackUnit (g ≫ h) M U s))

/-- If `e₁` takes `s` to `t` and `e₂` takes `t` to `r`, then `e₁ ≪≫ e₂` takes `s` to `r`. -/
theorem modulesHomApp_trans {X : Scheme.{u}} {M N P : X.Modules} (e₁ : M ≅ N) (e₂ : N ≅ P)
    (U : X.Opens) {s : Γ(M, U)} {t : Γ(N, U)} {r : Γ(P, U)}
    (h₁ : Scheme.Modules.Hom.app e₁.hom U s = t)
    (h₂ : Scheme.Modules.Hom.app e₂.hom U t = r) :
    Scheme.Modules.Hom.app (e₁ ≪≫ e₂).hom U s = r := by
  subst h₁; subst h₂; rfl

/-- For `f = g`, the isomorphism `f^* ℳ ≅ g^* ℳ` takes the pullback of a section along `f` to its
pullback along `g`. -/
theorem modulesPullbackUnit_pullbackCongr_hom {X Y : Scheme.{u}} {f g : X ⟶ Y} (hf : f = g)
    (M : Y.Modules) (U : Y.Opens) (s : Γ(M, U)) :
    Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr hf).hom.app M) (f ⁻¹ᵁ U)
        (modulesPullbackUnit f M U s)
      = ((Scheme.Modules.pullback g).obj M).presheaf.map
          (eqToHom (show f ⁻¹ᵁ U = g ⁻¹ᵁ U by rw [hf])).op (modulesPullbackUnit g M U s) := by
  subst hf
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Scheme.Modules.Hom.id_app, eqToHom_refl, CategoryTheory.op_id]
  rw [CategoryTheory.Functor.map_id]

/-! ### Restriction of sections -/

/-- An isomorphism of modules followed by its inverse is the identity on sections. -/
theorem _root_.AlgebraicGeometry.modulesHomApp_inv_hom {Z : Scheme.{u}} {M N : Z.Modules}
    (e : M ≅ N) (U : Z.Opens) (x : Γ(M, U)) :
    Scheme.Modules.Hom.app e.inv U (Scheme.Modules.Hom.app e.hom U x) = x :=
  congr($(e.hom_inv_id).app U x)

/-- The restriction of a section of a module from an open to itself is the section. -/
theorem presheaf_map_self {X : Scheme.{u}} (M : X.Modules) {U : X.Opens} (i : U ⟶ U)
    (y : Γ(M, U)) : M.presheaf.map i.op y = y := by
  rw [show i = 𝟙 U from Subsingleton.elim _ _]
  exact congr($(M.presheaf.map_id (.op U)) y)

/-- Two restrictions of a section are one restriction. -/
theorem presheaf_map_map {X : Scheme.{u}} (M : X.Modules) {U V W : X.Opens}
    (i : V ⟶ U) (i' : W ⟶ V) (i'' : W ⟶ U) (s : Γ(M, U)) :
    M.presheaf.map i'.op (M.presheaf.map i.op s) = M.presheaf.map i''.op s := by
  rw [show i'' = i' ≫ i from Subsingleton.elim _ _, CategoryTheory.op_comp,
    CategoryTheory.Functor.map_comp]
  rfl

/-- A morphism of modules commutes with the restriction of sections. -/
theorem homApp_presheaf_map {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens}
    (i : V ⟶ U) (s : Γ(M, U)) :
    Scheme.Modules.Hom.app φ V (M.presheaf.map i.op s)
      = N.presheaf.map i.op (Scheme.Modules.Hom.app φ U s) := by
  have h := congrArg (fun f : M.presheaf.obj (.op U) ⟶ N.presheaf.obj (.op V) ↦
    ConcreteCategory.hom f s) (φ.mapPresheaf.naturality i.op)
  simpa only [ConcreteCategory.comp_apply, Scheme.Modules.mapPresheaf_app] using h

/-- The pullback of sections commutes with restriction. -/
theorem modulesPullbackUnit_map {X Y : Scheme.{u}} (g : X ⟶ Y) (F : Y.Modules) {U V : Y.Opens}
    (hVU : V ≤ U) (s : Γ(F, U)) :
    modulesPullbackUnit g F V (F.presheaf.map (homOfLE hVU).op s)
      = ((Scheme.Modules.pullback g).obj F).presheaf.map
          (homOfLE (show g ⁻¹ᵁ V ≤ g ⁻¹ᵁ U from fun _ hz ↦ hVU hz)).op
          (modulesPullbackUnit g F U s) :=
  homApp_presheaf_map ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F)
    (homOfLE hVU) s

/-- For an open `U` with `g⁻¹U = X`, the pullback of a section over `U` to a global section of `g^*
ℱ`. -/
def modulesPullbackUnitTop {X Y : Scheme.{u}} (g : X ⟶ Y) (F : Y.Modules) (U : Y.Opens)
    (hU : g ⁻¹ᵁ U = ⊤) (s : Γ(F, U)) : Γ((Scheme.Modules.pullback g).obj F, ⊤) :=
  ((Scheme.Modules.pullback g).obj F).presheaf.map (homOfLE hU.ge).op
    (modulesPullbackUnit g F U s)

/-- For `g ≫ h = k`, the isomorphism `g^* h^* ℳ ≅ k^* ℳ` takes the successive pullbacks of a section
to its pullback along `k`. -/
theorem modulesPullbackUnit_pullbackCompCongrIso_hom {X Y Z : Scheme.{u}} (g : X ⟶ Y)
    (h : Y ⟶ Z) {k : X ⟶ Z} (hk : g ≫ h = k) (M : Z.Modules) (U : Z.Opens) (s : Γ(M, U)) :
    Scheme.Modules.Hom.app (pullbackCompCongrIso g h hk M).hom ((g ≫ h) ⁻¹ᵁ U)
        (modulesPullbackUnit g ((Scheme.Modules.pullback h).obj M) (h ⁻¹ᵁ U)
          (modulesPullbackUnit h M U s))
      = ((Scheme.Modules.pullback k).obj M).presheaf.map
          (eqToHom (show (g ≫ h) ⁻¹ᵁ U = k ⁻¹ᵁ U by rw [hk])).op
          (modulesPullbackUnit k M U s) :=
  modulesHomApp_trans _ _ _ (modulesPullbackUnit_pullbackComp_hom g h M U s)
    (modulesPullbackUnit_pullbackCongr_hom hk M U s)

/-- For `g ≫ h = k`, the isomorphism `k^* ℳ ≅ g^* h^* ℳ` takes the pullback of a section along `k`
to its successive pullbacks. -/
theorem modulesPullbackUnit_pullbackCompCongrIso_inv {X Y Z : Scheme.{u}} (g : X ⟶ Y)
    (h : Y ⟶ Z) {k : X ⟶ Z} (hk : g ≫ h = k) (M : Z.Modules) (U : Z.Opens) (s : Γ(M, U)) :
    Scheme.Modules.Hom.app (pullbackCompCongrIso g h hk M).inv (k ⁻¹ᵁ U)
        (modulesPullbackUnit k M U s)
      = ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback h).obj M)).presheaf.map
          (eqToHom (show k ⁻¹ᵁ U = (g ≫ h) ⁻¹ᵁ U by rw [hk])).op
          (modulesPullbackUnit g ((Scheme.Modules.pullback h).obj M) (h ⁻¹ᵁ U)
            (modulesPullbackUnit h M U s)) := by
  subst hk
  simp only [eqToHom_refl, CategoryTheory.op_id]
  rw [CategoryTheory.Functor.map_id]
  exact modulesPullbackUnit_pullbackComp_inv g h M U s

/-- The restriction of `s ⊗ t` is the tensor of the restrictions. -/
theorem toTensorSheafSection_presheaf_map {X : Scheme.{u}} (A B : X.Modules) {U V : X.Opens}
    (i : V ⟶ U) (s : Γ(A, U)) (t : Γ(B, U)) :
    (Scheme.Modules.presheaf (X := X)
        ((((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨(X.toRingedSpace).presheaf, (X.toRingedSpace).IsSheaf⟩).obj (A)).obj (B)))).map i.op
        (toTensorSheafSection X.toRingedSpace A B (op U) (s ⊗ₜ t))
      = toTensorSheafSection X.toRingedSpace A B (op V)
          (A.presheaf.map i.op s ⊗ₜ B.presheaf.map i.op t) :=
  (PresheafOfModules.naturality_apply
    ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
      ⟨(X.toRingedSpace).presheaf, (X.toRingedSpace).IsSheaf⟩).unit.app
        (PresheafOfModules.tensorObj (O := (X.toRingedSpace).presheaf) A.val B.val)) i.op
    (s ⊗ₜ[X.presheaf.obj (op U)] t)).symm

/-! ### Sections of an external tensor product -/

open CategoryTheory.Limits in
/-- For sections `x` of `ℱ` over `U` and `y` of `𝒢` over `V`, the section `x ⊠ y = pr₁^* x ⊗ pr₂^*
y` of `ℱ ⊠ 𝒢` over an open `W ≤ pr₁⁻¹U ⊓ pr₂⁻¹V`. -/
def externalTensorSection {S P Q : Scheme.{u}} (p : P ⟶ S) (q : Q ⟶ S) (F : P.Modules)
    (G : Q.Modules) {U : P.Opens} {V : Q.Opens} (x : Γ(F, U)) (y : Γ(G, V))
    (W : (pullback p q).Opens) (hW₁ : W ≤ pullback.fst p q ⁻¹ᵁ U)
    (hW₂ : W ≤ pullback.snd p q ⁻¹ᵁ V) :
    Γ(externalTensorProduct p q F G, W) :=
  toTensorSheafSection (pullback p q).toRingedSpace
    ((Scheme.Modules.pullback (pullback.fst p q)).obj F)
    ((Scheme.Modules.pullback (pullback.snd p q)).obj G) (op W)
    (((Scheme.Modules.pullback (pullback.fst p q)).obj F).presheaf.map (homOfLE hW₁).op
        (modulesPullbackUnit (pullback.fst p q) F U x) ⊗ₜ
      ((Scheme.Modules.pullback (pullback.snd p q)).obj G).presheaf.map (homOfLE hW₂).op
        (modulesPullbackUnit (pullback.snd p q) G V y))

/-- For `g ≫ h = k` and `W ≤ h⁻¹U`, the isomorphism `g^* h^* ℳ ≅ k^* ℳ` takes the pullback of the
restriction to `W` of `h^* s` to the restriction of `k^* s`. -/
private theorem restrict_pullbackCompCongrIso_hom {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z)
    {k : X ⟶ Z} (hk : g ≫ h = k) (M : Z.Modules) {U : Z.Opens} (W : Y.Opens)
    (hW : W ≤ h ⁻¹ᵁ U) (hj : g ⁻¹ᵁ W ≤ k ⁻¹ᵁ U) (s : Γ(M, U)) :
    Scheme.Modules.Hom.app (pullbackCompCongrIso g h hk M).hom (g ⁻¹ᵁ W)
        (modulesPullbackUnit g ((Scheme.Modules.pullback h).obj M) W
          (((Scheme.Modules.pullback h).obj M).presheaf.map (homOfLE hW).op
            (modulesPullbackUnit h M U s)))
      = ((Scheme.Modules.pullback k).obj M).presheaf.map (homOfLE hj).op
          (modulesPullbackUnit k M U s) := by
  have hW' : g ⁻¹ᵁ W ≤ g ⁻¹ᵁ (h ⁻¹ᵁ U) := fun _ hz ↦ hW hz
  rw [modulesPullbackUnit_map, homApp_presheaf_map]
  exact (congrArg (((Scheme.Modules.pullback k).obj M).presheaf.map (homOfLE hW').op)
    (modulesPullbackUnit_pullbackCompCongrIso_hom g h hk M U s)).trans
      (presheaf_map_map _ _ _ _ _)

open CategoryTheory.Limits in
/-- For morphisms `j : X ⟶ P` and `j' : X ⟶ Q` that agree over `S`, the isomorphism `(j, j')^* (ℱ ⊠
𝒢) ≅ j^* ℱ ⊗ j'^* 𝒢` takes the pullback of `x ⊠ y` to `j^* x ⊗ j'^* y`. -/
theorem externalTensorProductPullbackLiftIso_hom_externalTensorSection
    {X S P Q : Scheme.{u}} (p : P ⟶ S) (q : Q ⟶ S) (j : X ⟶ P) (j' : X ⟶ Q)
    (hcomm : j ≫ p = j' ≫ q) (F : P.Modules) (G : Q.Modules) {U : P.Opens} {V : Q.Opens}
    (x : Γ(F, U)) (y : Γ(G, V)) (W : (pullback p q).Opens)
    (hW₁ : W ≤ pullback.fst p q ⁻¹ᵁ U) (hW₂ : W ≤ pullback.snd p q ⁻¹ᵁ V)
    (hj₁ : pullback.lift j j' hcomm ⁻¹ᵁ W ≤ j ⁻¹ᵁ U)
    (hj₂ : pullback.lift j j' hcomm ⁻¹ᵁ W ≤ j' ⁻¹ᵁ V) :
    Scheme.Modules.Hom.app (externalTensorProductPullbackLiftIso p q j j' hcomm F G).hom
        (pullback.lift j j' hcomm ⁻¹ᵁ W)
        (modulesPullbackUnit (pullback.lift j j' hcomm) (externalTensorProduct p q F G) W
          (externalTensorSection p q F G x y W hW₁ hW₂))
      = toTensorSheafSection X.toRingedSpace ((Scheme.Modules.pullback j).obj F)
          ((Scheme.Modules.pullback j').obj G) (op (pullback.lift j j' hcomm ⁻¹ᵁ W))
          (((Scheme.Modules.pullback j).obj F).presheaf.map (homOfLE hj₁).op
              (modulesPullbackUnit j F U x) ⊗ₜ
            ((Scheme.Modules.pullback j').obj G).presheaf.map (homOfLE hj₂).op
              (modulesPullbackUnit j' G V y)) := by
  have step1 := schemePullbackTensorIso_hom_modulesPullbackUnit (pullback.lift j j' hcomm)
    ((Scheme.Modules.pullback (pullback.fst p q)).obj F)
    ((Scheme.Modules.pullback (pullback.snd p q)).obj G) W
    (((Scheme.Modules.pullback (pullback.fst p q)).obj F).presheaf.map (homOfLE hW₁).op
      (modulesPullbackUnit (pullback.fst p q) F U x))
    (((Scheme.Modules.pullback (pullback.snd p q)).obj G).presheaf.map (homOfLE hW₂).op
      (modulesPullbackUnit (pullback.snd p q) G V y))
  have step2 := tensorSheafMapIso_hom_toTensorSheafSection
    (pullbackCompCongrIso (pullback.lift j j' hcomm) (pullback.fst p q)
      (pullback.lift_fst j j' hcomm) F)
    (pullbackCompCongrIso (pullback.lift j j' hcomm) (pullback.snd p q)
      (pullback.lift_snd j j' hcomm) G) (pullback.lift j j' hcomm ⁻¹ᵁ W)
    (modulesPullbackUnit (pullback.lift j j' hcomm)
      ((Scheme.Modules.pullback (pullback.fst p q)).obj F) W
      (((Scheme.Modules.pullback (pullback.fst p q)).obj F).presheaf.map (homOfLE hW₁).op
        (modulesPullbackUnit (pullback.fst p q) F U x)))
    (modulesPullbackUnit (pullback.lift j j' hcomm)
      ((Scheme.Modules.pullback (pullback.snd p q)).obj G) W
      (((Scheme.Modules.pullback (pullback.snd p q)).obj G).presheaf.map (homOfLE hW₂).op
        (modulesPullbackUnit (pullback.snd p q) G V y)))
  have step3a := restrict_pullbackCompCongrIso_hom (pullback.lift j j' hcomm) (pullback.fst p q)
    (pullback.lift_fst j j' hcomm) F W hW₁ hj₁ x
  have step3b := restrict_pullbackCompCongrIso_hom (pullback.lift j j' hcomm) (pullback.snd p q)
    (pullback.lift_snd j j' hcomm) G W hW₂ hj₂ y
  exact modulesHomApp_trans _ _ _ step1 (step2.trans (congrArg₂
    (fun z w ↦ toTensorSheafSection X.toRingedSpace _ _ _ (z ⊗ₜ w)) step3a step3b))

/-! ### Pullback along a factorization -/

/-- For `g ≫ h = k`, the isomorphism `k^* ℳ ≅ g^* h^* ℳ` takes the pullback of a section, restricted
to `W`, to its successive pullbacks, restricted to `W`. -/
private theorem restrict_pullbackCompCongrIso_inv {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z)
    {k : X ⟶ Z} (hk : g ≫ h = k) (M : Z.Modules) {U : Z.Opens} (W : X.Opens) (hW : W ≤ k ⁻¹ᵁ U)
    (hW' : W ≤ g ⁻¹ᵁ (h ⁻¹ᵁ U)) (s : Γ(M, U)) :
    Scheme.Modules.Hom.app (pullbackCompCongrIso g h hk M).inv W
        (((Scheme.Modules.pullback k).obj M).presheaf.map (homOfLE hW).op
          (modulesPullbackUnit k M U s)) =
      ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback h).obj M)).presheaf.map
        (homOfLE hW').op (modulesPullbackUnit g ((Scheme.Modules.pullback h).obj M) (h ⁻¹ᵁ U)
          (modulesPullbackUnit h M U s)) :=
  (homApp_presheaf_map _ _ _).trans ((congrArg _
    (modulesPullbackUnit_pullbackCompCongrIso_inv g h hk M U s)).trans
      (presheaf_map_map _ _ _ _ _))

/-- If a morphism `𝒩 ⟶ 𝒜 ⊗ ℬ` takes a section `z` to `x ⊗ y`, then it takes the restriction of `z`
to the tensor of the restrictions of `x` and `y`. -/
theorem homApp_presheaf_map_eq_toTensorSheafSection {X : Scheme.{u}} {N A B : X.Modules}
    (φ : N ⟶ (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨(X.toRingedSpace).presheaf, (X.toRingedSpace).IsSheaf⟩).obj (A)).obj (B) : X.Modules))
    {U V : X.Opens} (i : V ⟶ U) {z : Γ(N, U)} {x : Γ(A, U)} {y : Γ(B, U)}
    (h : Scheme.Modules.Hom.app φ U z =
      toTensorSheafSection X.toRingedSpace A B (op U) (x ⊗ₜ y)) :
    Scheme.Modules.Hom.app φ V (N.presheaf.map i.op z) =
      toTensorSheafSection X.toRingedSpace A B (op V)
        (A.presheaf.map i.op x ⊗ₜ B.presheaf.map i.op y) :=
  (homApp_presheaf_map φ i z).trans ((congrArg _ h).trans
    (toTensorSheafSection_presheaf_map A B i x y))

open CategoryTheory.Limits in
/-- Let `j : X ⟶ P ×_S Q` have the components `k₁ ≫ u` and `k₂ ≫ v`. The isomorphism
`j^* (ℱ ⊠ 𝒢) ≅ k₁^* u^* ℱ ⊗ k₂^* v^* 𝒢` takes the pullback of `x ⊠ y` to the tensor of the
successive pullbacks of `x` and `y`. -/
theorem tensorSheafMapIso_externalTensorProductPullbackLiftIso_hom_externalTensorSection
    {X S P Q P' Q' : Scheme.{u}} (p : P ⟶ S) (q : Q ⟶ S) {j : X ⟶ pullback p q} {j₁ : X ⟶ P}
    {j₂ : X ⟶ Q} (hcomm : j₁ ≫ p = j₂ ≫ q) (hj : pullback.lift j₁ j₂ hcomm = j) {k₁ : X ⟶ P'}
    {u : P' ⟶ P} (h₁ : k₁ ≫ u = j₁) {k₂ : X ⟶ Q'} {v : Q' ⟶ Q} (h₂ : k₂ ≫ v = j₂)
    (F : P.Modules) (G : Q.Modules) {U : P.Opens} {V : Q.Opens} (x : Γ(F, U)) (y : Γ(G, V))
    (W : (pullback p q).Opens) (hW₁ : W ≤ pullback.fst p q ⁻¹ᵁ U)
    (hW₂ : W ≤ pullback.snd p q ⁻¹ᵁ V) (hj₁ : j ⁻¹ᵁ W ≤ k₁ ⁻¹ᵁ (u ⁻¹ᵁ U))
    (hj₂ : j ⁻¹ᵁ W ≤ k₂ ⁻¹ᵁ (v ⁻¹ᵁ V)) :
    Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr hj.symm).app _ ≪≫
        externalTensorProductPullbackLiftIso p q j₁ j₂ hcomm F G ≪≫
        tensorSheafMapIso (pullbackCompCongrIso k₁ u h₁ F).symm
          (pullbackCompCongrIso k₂ v h₂ G).symm).hom (j ⁻¹ᵁ W)
        (modulesPullbackUnit j (externalTensorProduct p q F G) W
          (externalTensorSection p q F G x y W hW₁ hW₂)) =
      toTensorSheafSection X.toRingedSpace
        ((Scheme.Modules.pullback k₁).obj ((Scheme.Modules.pullback u).obj F))
        ((Scheme.Modules.pullback k₂).obj ((Scheme.Modules.pullback v).obj G)) (op (j ⁻¹ᵁ W))
        (((Scheme.Modules.pullback k₁).obj ((Scheme.Modules.pullback u).obj F)).presheaf.map
            (homOfLE hj₁).op (modulesPullbackUnit k₁ _ (u ⁻¹ᵁ U) (modulesPullbackUnit u F U x)) ⊗ₜ
          ((Scheme.Modules.pullback k₂).obj ((Scheme.Modules.pullback v).obj G)).presheaf.map
            (homOfLE hj₂).op
            (modulesPullbackUnit k₂ _ (v ⁻¹ᵁ V) (modulesPullbackUnit v G V y))) := by
  subst hj h₁ h₂
  refine modulesHomApp_trans _ _ _ ((modulesPullbackUnit_pullbackCongr_hom rfl _ W _).trans
    (presheaf_map_self _ _ _)) (modulesHomApp_trans _ _ _
      (externalTensorProductPullbackLiftIso_hom_externalTensorSection p q _ _ hcomm F G x y W hW₁
        hW₂ hj₁ hj₂) ((tensorSheafMapIso_hom_toTensorSheafSection _ _ _ _ _).trans ?_))
  exact congrArg₂ (fun z w ↦ toTensorSheafSection X.toRingedSpace _ _ _ (z ⊗ₜ w))
    (restrict_pullbackCompCongrIso_inv k₁ u rfl F _ _ hj₁ x)
    (restrict_pullbackCompCongrIso_inv k₂ v rfl G _ _ hj₂ y)

end DCAG.ExternalTensorPullback
