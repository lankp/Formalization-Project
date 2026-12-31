/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/ZariskiHomAmalgamation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.ExtendScalarsCancel
public import Mathlib.CategoryTheory.Sites.Descent.Precoverage
public import Preliminaries.SheavesOnSpaces.Glueing.MapGluing
public import SchemeTheory.Descent.PullbackSectionsSheaf.HomPresheaf
public import SchemeTheory.LimitsOfSchemes.EventualMapEq

/-!
# Gluing morphisms of sheaves of modules

Let $A$ and $B$ be sheaves of modules on a scheme $X$. Morphisms $A|_{W_i} \to B|_{W_i}$ on the
members of an open covering that agree on overlaps glue to a morphism $A \to B$. So
$T \mapsto \operatorname{Hom}(A_T, B_T)$ is a sheaf for the Zariski topology.

## Main definitions

* `AlgebraicGeometry.restrictHomOfPullbackHom`: a morphism of pullbacks along an open immersion,
  read as a morphism of restrictions.
* `AlgebraicGeometry.localApp`: the map on sections over `V ⊆ W` of a morphism of restrictions to
  `W`.
* `AlgebraicGeometry.restrictLocal`: the restriction of a morphism of restrictions to a smaller
  open.

## Main results

* `AlgebraicGeometry.exists_hom_of_localHoms`: morphisms glue along an open covering.
* `AlgebraicGeometry.isPrestackFor_zariski`: descent of morphisms for a Zariski covering family.
* `AlgebraicGeometry.isPrestack_modulePullbackPseudofunctor`,
  `AlgebraicGeometry.isSheaf_presheafHom_zariski`: the presheaf of morphisms is a Zariski sheaf.
* `AlgebraicGeometry.restrictFunctorIsoPullback_comp`: the comparison of restriction with pullback
  is compatible with composition.

## References

* [Stacks Project, Tag 03DT](https://stacks.math.columbia.edu/tag/03DT)
* [Stacks Project, Tag 04TQ](https://stacks.math.columbia.edu/tag/04TQ)
-/

@[expose] public section

open CategoryTheory Opposite
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- The mate of the canonical isomorphism between two left adjoints of one functor is the
identity. -/
lemma conjugateEquiv_leftAdjointUniq_hom {C D : Type*} [Category C] [Category D]
    {L L' : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (adj' : L' ⊣ R) :
    conjugateEquiv adj' adj (Adjunction.leftAdjointUniq adj adj').hom = 𝟙 R := by
  rw [← Equiv.eq_symm_apply]
  refine NatTrans.ext (funext fun X ↦ (adj.homEquiv X _).injective ?_)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Adjunction.unit_leftAdjointUniq_hom_app]
  simp

/-- A composite of four restriction maps of a module that returns to its first open is the
identity. -/
lemma presheaf_map_comp₄_self {X : Scheme.{u}} (M : X.Modules) {A B C D : (X.Opens)ᵒᵖ}
    (h₁ : A ⟶ B) (h₂ : B ⟶ C) (h₃ : C ⟶ D) (h₄ : D ⟶ A) :
    M.presheaf.map h₁ ≫ M.presheaf.map h₂ ≫ M.presheaf.map h₃ ≫ M.presheaf.map h₄ = 𝟙 _ := by
  have h : h₁ ≫ h₂ ≫ h₃ ≫ h₄ = 𝟙 A := Subsingleton.elim _ _
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, h]
  exact M.presheaf.map_id A

/-- The component at `U` of the restriction of `φ` along an open immersion `f` is the component of
`φ` at `f ''ᵁ U`. -/
lemma restrictFunctor_map_app {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {M N : Y.Modules} (φ : M ⟶ N) (U : X.Opens) :
    ((Scheme.Modules.restrictFunctor f).map φ).app U = φ.app (f ''ᵁ U) := rfl

/-- The mate of `restrictFunctorComp` under `conjugateEquiv` is `pushforwardComp`. -/
lemma conjugateEquiv_restrictFunctorComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    conjugateEquiv ((Scheme.Modules.restrictAdjunction g).comp
        (Scheme.Modules.restrictAdjunction f))
      (Scheme.Modules.restrictAdjunction (f ≫ g))
      (Scheme.Modules.restrictFunctorComp f g).hom =
      (Scheme.Modules.pushforwardComp f g).hom := by
  refine NatTrans.ext (funext fun M ↦ Scheme.Modules.hom_ext _ _ fun U ↦ ?_)
  rw [conjugateEquiv_apply_app]
  simp only [Scheme.Modules.Hom.comp_app, Adjunction.comp_counit_app,
    Scheme.Modules.pushforward_map_app, Scheme.Modules.restrictAdjunction_unit_app_app,
    Scheme.Modules.restrictFunctorComp_hom_app_app,
    Scheme.Modules.restrictAdjunction_counit_app_app,
    Scheme.Modules.pushforwardComp_hom_app_app]
  simp only [restrictFunctor_map_app, Scheme.Modules.restrictAdjunction_counit_app_app,
    Functor.comp_obj, Scheme.Modules.pushforward_obj_presheaf_map]
  exact presheaf_map_comp₄_self M _ _ _ _

/-- The comparison of restriction with pullback is the mate of the identity. -/
lemma conjugateEquiv_restrictFunctorIsoPullback_hom {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] :
    conjugateEquiv (Scheme.Modules.pullbackPushforwardAdjunction f)
      (Scheme.Modules.restrictAdjunction f)
      (Scheme.Modules.restrictFunctorIsoPullback f).hom = 𝟙 (Scheme.Modules.pushforward f) :=
  conjugateEquiv_leftAdjointUniq_hom _ _

/-- The comparison of restriction with pullback is compatible with the composition of open
immersions. -/
lemma restrictFunctorIsoPullback_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    Scheme.Modules.restrictFunctorIsoPullback (f ≫ g) ≪≫
        (Scheme.Modules.pullbackComp f g).symm =
      Scheme.Modules.restrictFunctorComp f g ≪≫
        Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback g)
          (Scheme.Modules.restrictFunctor f) ≪≫
        Functor.isoWhiskerLeft (Scheme.Modules.pullback g)
          (Scheme.Modules.restrictFunctorIsoPullback f) := by
  refine Iso.ext ?_
  change (Scheme.Modules.restrictFunctorIsoPullback (f ≫ g)).hom ≫
        (Scheme.Modules.pullbackComp f g).inv =
      (Scheme.Modules.restrictFunctorComp f g).hom ≫
        Functor.whiskerRight (Scheme.Modules.restrictFunctorIsoPullback g).hom
          (Scheme.Modules.restrictFunctor f) ≫
        Functor.whiskerLeft (Scheme.Modules.pullback g)
          (Scheme.Modules.restrictFunctorIsoPullback f).hom
  refine (conjugateEquiv ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
    (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.restrictAdjunction (f ≫ g))).injective ?_
  rw [← conjugateEquiv_comp _ (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)) _,
    ← conjugateEquiv_comp _ ((Scheme.Modules.restrictAdjunction g).comp
      (Scheme.Modules.restrictAdjunction f)) _,
    ← conjugateEquiv_comp _ ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.restrictAdjunction f)) _,
    conjugateEquiv_whiskerLeft, conjugateEquiv_whiskerRight,
    conjugateEquiv_restrictFunctorComp, conjugateEquiv_restrictFunctorIsoPullback_hom,
    conjugateEquiv_restrictFunctorIsoPullback_hom,
    Scheme.Modules.conjugateEquiv_pullbackComp_inv,
    conjugateEquiv_restrictFunctorIsoPullback_hom]
  simp

/-- A morphism of pullbacks along an open immersion, read as a morphism of restrictions. -/
noncomputable def restrictHomOfPullbackHom {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {A B : Y.Modules}
    (θ : (Scheme.Modules.pullback f).obj A ⟶ (Scheme.Modules.pullback f).obj B) :
    Scheme.Modules.restrict A f ⟶ Scheme.Modules.restrict B f :=
  (Scheme.Modules.restrictFunctorIsoPullback f).hom.app A ≫ θ ≫
    (Scheme.Modules.restrictFunctorIsoPullback f).inv.app B

/-- `restrictHomOfPullbackHom` carries the pullback of a morphism to its restriction. -/
lemma restrictHomOfPullbackHom_map {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {A B : Y.Modules} (ψ : A ⟶ B) :
    restrictHomOfPullbackHom f ((Scheme.Modules.pullback f).map ψ) =
      (Scheme.Modules.restrictFunctor f).map ψ := by
  rw [restrictHomOfPullbackHom, ← Category.assoc,
    ← (Scheme.Modules.restrictFunctorIsoPullback f).hom.naturality ψ]
  simp

/-- `restrictHomOfPullbackHom` is injective. -/
lemma restrictHomOfPullbackHom_injective {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {A B : Y.Modules} {θ₁ θ₂ : (Scheme.Modules.pullback f).obj A ⟶
      (Scheme.Modules.pullback f).obj B}
    (h : restrictHomOfPullbackHom f θ₁ = restrictHomOfPullbackHom f θ₂) : θ₁ = θ₂ := by
  rw [restrictHomOfPullbackHom, restrictHomOfPullbackHom] at h
  exact (Iso.cancel_iso_inv_right _ _ ((Scheme.Modules.restrictFunctorIsoPullback f).app B)).mp
    ((Iso.cancel_iso_hom_left ((Scheme.Modules.restrictFunctorIsoPullback f).app A) _ _).mp h)

/-- Under `restrictHomOfPullbackHom`, the pullback along `f` of a morphism over `Z` is its
restriction along `f`. -/
lemma restrictHomOfPullbackHom_pullHom_comp {Y Z X : Scheme.{u}} (f : Y ⟶ Z) (g : Z ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion g] {A B : X.Modules}
    (θ : (Scheme.Modules.pullback g).obj A ⟶ (Scheme.Modules.pullback g).obj B) :
    restrictHomOfPullbackHom (f ≫ g)
        (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := modulePullbackPseudofunctor)
          θ f (f ≫ g) (f ≫ g) rfl rfl) =
      (Scheme.Modules.restrictFunctorComp f g).hom.app A ≫
        (Scheme.Modules.restrictFunctor f).map (restrictHomOfPullbackHom g θ) ≫
        (Scheme.Modules.restrictFunctorComp f g).inv.app B := by
  have hcoh := restrictFunctorIsoPullback_comp f g
  have hA := congr_app (congrArg Iso.hom hcoh) A
  have hB := congr_app (congrArg Iso.inv hcoh) B
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerRight_inv, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Category.assoc] at hA hB
  rw [modulePullbackPseudofunctor_pullHom f g (f ≫ g) rfl A B θ]
  simp only [restrictHomOfPullbackHom, Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_inv,
    Iso.refl_hom, NatTrans.id_app, Category.id_comp, Category.comp_id, Category.assoc]
  rw [reassoc_of% hA, hB]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.restrictFunctorIsoPullback f).hom.app
      ((Scheme.Modules.pullback g).obj A)),
    ← (Scheme.Modules.restrictFunctorIsoPullback f).hom.naturality θ]
  simp

/-- The comparison of the restrictions along equal morphisms is the identity if the morphisms are
the same. -/
lemma restrictFunctorCongr_rfl_hom_app {X Y : Scheme.{u}} {f : X ⟶ Y} [IsOpenImmersion f]
    (h : f = f) (M : Y.Modules) :
    (Scheme.Modules.restrictFunctorCongr h).hom.app M = 𝟙 _ := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  rw [Scheme.Modules.restrictFunctorCongr_hom_app_app]
  exact (congrArg M.presheaf.map (Subsingleton.elim _ (𝟙 _))).trans (M.presheaf.map_id _)

/-- The inverse of the comparison of the restrictions along equal morphisms is the identity if the
morphisms are the same. -/
lemma restrictFunctorCongr_rfl_inv_app {X Y : Scheme.{u}} {f : X ⟶ Y} [IsOpenImmersion f]
    (h : f = f) (M : Y.Modules) :
    (Scheme.Modules.restrictFunctorCongr h).inv.app M = 𝟙 _ := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  rw [Scheme.Modules.restrictFunctorCongr_inv_app_app]
  exact (congrArg M.presheaf.map (Subsingleton.elim _ (𝟙 _))).trans (M.presheaf.map_id _)

/-- The version of `restrictHomOfPullbackHom_pullHom_comp` for a factorization `f ≫ g = h`. -/
lemma restrictHomOfPullbackHom_pullHom {Y Z X : Scheme.{u}} (f : Y ⟶ Z) (g : Z ⟶ X) (h : Y ⟶ X)
    (w : f ≫ g = h) [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion h]
    {A B : X.Modules}
    (θ : (Scheme.Modules.pullback g).obj A ⟶ (Scheme.Modules.pullback g).obj B) :
    restrictHomOfPullbackHom h
        (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := modulePullbackPseudofunctor)
          θ f h h w w) =
      (Scheme.Modules.restrictFunctorCongr w).inv.app A ≫
        (Scheme.Modules.restrictFunctorComp f g).hom.app A ≫
        (Scheme.Modules.restrictFunctor f).map (restrictHomOfPullbackHom g θ) ≫
        (Scheme.Modules.restrictFunctorComp f g).inv.app B ≫
        (Scheme.Modules.restrictFunctorCongr w).hom.app B := by
  subst w
  rw [restrictFunctorCongr_rfl_inv_app, restrictFunctorCongr_rfl_hom_app, Category.id_comp,
    restrictHomOfPullbackHom_pullHom_comp f g θ]
  simp

section Gluing

variable {X : Scheme.{u}} {A B : X.Modules}

/-- Any two restriction maps of a module with the same source and target agree. -/
lemma presheaf_map_eq (M : X.Modules) {P Q : (X.Opens)ᵒᵖ} (h h' : P ⟶ Q) :
    M.presheaf.map h = M.presheaf.map h' := by
  rw [Subsingleton.elim h h']

/-- A composite of two restriction maps of a module is a restriction map, followed by a further
morphism. -/
lemma presheaf_map_comp₂_assoc (M : X.Modules) {P Q R : (X.Opens)ᵒᵖ} (h₁ : P ⟶ Q) (h₂ : Q ⟶ R)
    (h₃ : P ⟶ R) {Z : Ab} (k : M.presheaf.obj R ⟶ Z) :
    M.presheaf.map h₁ ≫ M.presheaf.map h₂ ≫ k = M.presheaf.map h₃ ≫ k := by
  rw [← Category.assoc, ← Functor.map_comp, Subsingleton.elim (h₁ ≫ h₂) h₃]

/-- A composite of two restriction maps of a module is a restriction map. -/
lemma presheaf_map_comp₂ (M : X.Modules) {P Q R : (X.Opens)ᵒᵖ} (h₁ : P ⟶ Q) (h₂ : Q ⟶ R)
    (h₃ : P ⟶ R) : M.presheaf.map h₁ ≫ M.presheaf.map h₂ = M.presheaf.map h₃ := by
  rw [← Functor.map_comp, Subsingleton.elim (h₁ ≫ h₂) h₃]

/-- The sections map over `V ≤ W` of a morphism of restrictions to the open `W`. -/
noncomputable def localApp {W : X.Opens}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι)
    (V : X.Opens) (hV : V ≤ W) : Γ(A, V) ⟶ Γ(B, V) :=
  A.presheaf.map (homOfLE (Scheme.Hom.image_preimage_le W.ι V)).op ≫
    (A.restrictAppIso W.ι (W.ι ⁻¹ᵁ V)).inv ≫ φ.app (W.ι ⁻¹ᵁ V) ≫
      (B.restrictAppIso W.ι (W.ι ⁻¹ᵁ V)).hom ≫
      B.presheaf.map (homOfLE (le_of_eq
        (AlgebraicGeometry.Scheme.Opens.image_preimage_ι hV).symm)).op

/-- The conjugate by `restrictAppIso` of a morphism of restrictions is natural in the open. -/
lemma restrictAppIso_conj_naturality {W : X.Opens}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι)
    {U U' : W.toScheme.Opens} (j : U' ⟶ U) :
    (A.restrictAppIso W.ι U).inv ≫ φ.app U ≫ (B.restrictAppIso W.ι U).hom ≫
        B.presheaf.map (W.ι.opensFunctor.map j).op =
      A.presheaf.map (W.ι.opensFunctor.map j).op ≫ (A.restrictAppIso W.ι U').inv ≫
        φ.app U' ≫ (B.restrictAppIso W.ι U').hom := by
  have hnat : (A.restrict W.ι).presheaf.map j.op ≫ φ.app U' =
      φ.app U ≫ (B.restrict W.ι).presheaf.map j.op := φ.mapPresheaf.naturality j.op
  rw [presheaf_map_eq B _ (homOfLE (Scheme.Hom.image_mono W.ι (leOfHom j))).op,
    ← Scheme.Modules.map_restrictAppIso_hom W.ι B j.op, ← reassoc_of% hnat,
    Scheme.Modules.restrictAppIso_inv_map_assoc W.ι A j.op,
    presheaf_map_eq A (homOfLE (Scheme.Hom.image_mono W.ι (leOfHom j))).op
      (W.ι.opensFunctor.map j).op]

/-- The naturality of `localApp`, for arbitrary restriction maps. -/
lemma localApp_naturality_aux {W : X.Opens}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι)
    {U U' : W.toScheme.Opens} (j : U' ⟶ U) {V V' : X.Opens}
    (a : op V ⟶ op (W.ι ''ᵁ U)) (b : op (W.ι ''ᵁ U) ⟶ op V) (c : op V ⟶ op V')
    (a' : op V' ⟶ op (W.ι ''ᵁ U')) (b' : op (W.ι ''ᵁ U') ⟶ op V') :
    (A.presheaf.map a ≫ (A.restrictAppIso W.ι U).inv ≫ φ.app U ≫
        (B.restrictAppIso W.ι U).hom ≫ B.presheaf.map b) ≫ B.presheaf.map c =
      A.presheaf.map c ≫ A.presheaf.map a' ≫ (A.restrictAppIso W.ι U').inv ≫ φ.app U' ≫
        (B.restrictAppIso W.ι U').hom ≫ B.presheaf.map b' := by
  have hb : B.presheaf.map b ≫ B.presheaf.map c =
      B.presheaf.map (W.ι.opensFunctor.map j).op ≫ B.presheaf.map b' := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact presheaf_map_eq B _ _
  have ha : A.presheaf.map a ≫ A.presheaf.map (W.ι.opensFunctor.map j).op =
      A.presheaf.map c ≫ A.presheaf.map a' := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact presheaf_map_eq A _ _
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hb,
    reassoc_of% (restrictAppIso_conj_naturality φ j), ← Category.assoc (A.presheaf.map a), ha,
    Category.assoc]

/-- `localApp` commutes with the restriction maps of `A` and `B`. -/
lemma localApp_naturality {W : X.Opens}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι)
    {V V' : X.Opens} (hV : V ≤ W) (hV' : V' ≤ W) (i : V' ⟶ V) :
    localApp φ V hV ≫ B.presheaf.map i.op = A.presheaf.map i.op ≫ localApp φ V' hV' := by
  rw [localApp, localApp]
  exact localApp_naturality_aux φ ((TopologicalSpace.Opens.map W.ι.base).map i) _ _ _ _ _

/-- On the open `W.ι ''ᵁ U`, `localApp φ` is the component of `φ` at `U`. -/
lemma localApp_image {W : X.Opens}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι)
    (U : W.toScheme.Opens) :
    localApp φ (W.ι ''ᵁ U) (Scheme.Opens.ι_image_le W U) =
      (A.restrictAppIso W.ι U).inv ≫ φ.app U ≫ (B.restrictAppIso W.ι U).hom := by
  have hj : U ≤ W.ι ⁻¹ᵁ (W.ι ''ᵁ U) := le_of_eq (W.ι.preimage_image_eq U).symm
  rw [localApp, presheaf_map_eq B _ (W.ι.opensFunctor.map (homOfLE hj)).op,
    restrictAppIso_conj_naturality φ (homOfLE hj),
    ← Category.assoc (A.presheaf.map _), presheaf_map_comp₂ A _ _ (𝟙 _),
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The sheaf of sets underlying a sheaf of modules on a scheme. -/
noncomputable def typeSheaf (A : X.Modules) : TopCat.Sheaf (Type u) X :=
  ⟨A.presheaf ⋙ forget Ab,
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget Ab) A.presheaf).mp A.isSheaf⟩

/-- A round trip of restriction maps of the structure sheaf is the identity. -/
lemma structurePresheaf_comp_self {P Q : (X.Opens)ᵒᵖ} (h₁ : P ⟶ Q) (h₂ : Q ⟶ P)
    (r : ToType (X.presheaf.obj P)) :
    X.presheaf.map h₂ (X.presheaf.map h₁ r) = r := by
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp, Subsingleton.elim (h₁ ≫ h₂) (𝟙 _),
    CategoryTheory.Functor.map_id]
  rfl

/-- `localApp` is linear over the structure sheaf. -/
lemma localApp_smul {W : X.Opens}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι)
    (V : X.Opens) (hV : V ≤ W) (r : Γ(X, V)) (s : Γ(A, V)) :
    localApp φ V hV (r • s) = r • localApp φ V hV s := by
  rw [localApp]
  simp only [CategoryTheory.comp_apply, Scheme.Modules.map_smul,
    Scheme.Modules.smul_restrictAppIso_inv_apply, Scheme.Modules.Hom.app_smul,
    Scheme.Modules.smul_restrictAppIso_hom_apply, CategoryTheory.Iso.hom_inv_id_apply]
  rw [structurePresheaf_comp_self]

/-- The local morphism of sheaves of sets defined by a morphism of restrictions. -/
noncomputable def localSheafHom {W : X.Opens}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι) :
    TopCat.Sheaf.LocalSheafHom (typeSheaf A) (typeSheaf B) W where
  app V hV := fun s ↦ localApp φ V hV s
  naturality _ _ hV hV' i s := ConcreteCategory.congr_hom (localApp_naturality φ hV hV' i) s

/-- The composites of restriction maps with two components of a morphism of restrictions agree if
their sources and targets do. -/
lemma conj_app_eq {W : X.Opens}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι)
    {U U' : W.toScheme.Opens} (j : U' ⟶ U) {V V' : X.Opens}
    (a : op V ⟶ op (W.ι ''ᵁ U)) (b : op (W.ι ''ᵁ U) ⟶ op V')
    (a' : op V ⟶ op (W.ι ''ᵁ U')) (b' : op (W.ι ''ᵁ U') ⟶ op V') :
    A.presheaf.map a ≫ (A.restrictAppIso W.ι U).inv ≫ φ.app U ≫
        (B.restrictAppIso W.ι U).hom ≫ B.presheaf.map b =
      A.presheaf.map a' ≫ (A.restrictAppIso W.ι U').inv ≫ φ.app U' ≫
        (B.restrictAppIso W.ι U').hom ≫ B.presheaf.map b' := by
  rw [← presheaf_map_comp₂ B (W.ι.opensFunctor.map j).op b' b,
    reassoc_of% (restrictAppIso_conj_naturality φ j), ← Category.assoc (A.presheaf.map a),
    presheaf_map_comp₂ A a (W.ι.opensFunctor.map j).op a']

/-- The version of `conj_app_eq` with two restriction maps on either side of the first component. -/
lemma conj_app_eq₂ {W : X.Opens}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι)
    {U U' : W.toScheme.Opens} (j : U' ⟶ U) {V V' P Q : X.Opens}
    (a₁ : op V ⟶ op P) (a₂ : op P ⟶ op (W.ι ''ᵁ U)) (b₁ : op (W.ι ''ᵁ U) ⟶ op Q)
    (b₂ : op Q ⟶ op V') (a' : op V ⟶ op (W.ι ''ᵁ U')) (b' : op (W.ι ''ᵁ U') ⟶ op V') :
    A.presheaf.map a₁ ≫ A.presheaf.map a₂ ≫ (A.restrictAppIso W.ι U).inv ≫ φ.app U ≫
        (B.restrictAppIso W.ι U).hom ≫ B.presheaf.map b₁ ≫ B.presheaf.map b₂ =
      A.presheaf.map a' ≫ (A.restrictAppIso W.ι U').inv ≫ φ.app U' ≫
        (B.restrictAppIso W.ι U').hom ≫ B.presheaf.map b' := by
  rw [presheaf_map_comp₂_assoc A a₁ a₂ (a₁ ≫ a₂), presheaf_map_comp₂ B b₁ b₂ (b₁ ≫ b₂)]
  exact conj_app_eq φ j _ _ a' b'

/-- The version of `conj_app_eq₂` with the comparison isomorphisms of a second open in between. -/
lemma conj_app_eq₃ {W W₀ : X.Opens}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι)
    {U U' : W.toScheme.Opens} (j : U' ⟶ U) {U₀ : W₀.toScheme.Opens} {V V' : X.Opens}
    (a₁ : op V ⟶ op (W₀.ι ''ᵁ U₀)) (a₂ : op (W₀.ι ''ᵁ U₀) ⟶ op (W.ι ''ᵁ U))
    (b₁ : op (W.ι ''ᵁ U) ⟶ op (W₀.ι ''ᵁ U₀)) (b₂ : op (W₀.ι ''ᵁ U₀) ⟶ op V')
    (a' : op V ⟶ op (W.ι ''ᵁ U')) (b' : op (W.ι ''ᵁ U') ⟶ op V') :
    A.presheaf.map a₁ ≫ (A.restrictAppIso W₀.ι U₀).inv ≫
        (A.presheaf.map a₂ ≫ (A.restrictAppIso W.ι U).inv ≫ φ.app U ≫
          (B.restrictAppIso W.ι U).hom ≫ B.presheaf.map b₁) ≫
        (B.restrictAppIso W₀.ι U₀).hom ≫ B.presheaf.map b₂ =
      A.presheaf.map a' ≫ (A.restrictAppIso W.ι U').inv ≫ φ.app U' ≫
        (B.restrictAppIso W.ι U').hom ≫ B.presheaf.map b' :=
  conj_app_eq₂ φ j a₁ a₂ b₁ b₂ a' b'

/-- The restriction to a smaller open of a morphism of restrictions. -/
noncomputable def restrictLocal {V W : X.Opens}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι) (hV : V ≤ W) :
    Scheme.Modules.restrict A V.ι ⟶ Scheme.Modules.restrict B V.ι :=
  (Scheme.Modules.restrictFunctorCongr (Scheme.homOfLE_ι X hV)).inv.app A ≫
    (Scheme.Modules.restrictFunctorComp (X.homOfLE hV) W.ι).hom.app A ≫
    (Scheme.Modules.restrictFunctor (X.homOfLE hV)).map φ ≫
    (Scheme.Modules.restrictFunctorComp (X.homOfLE hV) W.ι).inv.app B ≫
    (Scheme.Modules.restrictFunctorCongr (Scheme.homOfLE_ι X hV)).hom.app B

/-- The component of `restrictLocal φ hV` at `U`, for arbitrary restriction maps `a` and `b`. -/
lemma restrictLocal_app {V W : X.Opens}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι) (hV : V ≤ W)
    (U : V.toScheme.Opens)
    (a : op (V.ι ''ᵁ U) ⟶ op (W.ι ''ᵁ (X.homOfLE hV ''ᵁ U)))
    (b : op (W.ι ''ᵁ (X.homOfLE hV ''ᵁ U)) ⟶ op (V.ι ''ᵁ U)) :
    (restrictLocal φ hV).app U =
      A.presheaf.map a ≫ (A.restrictAppIso W.ι (X.homOfLE hV ''ᵁ U)).inv ≫
        φ.app (X.homOfLE hV ''ᵁ U) ≫
        (B.restrictAppIso W.ι (X.homOfLE hV ''ᵁ U)).hom ≫ B.presheaf.map b := by
  rw [restrictLocal]
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.restrictFunctorCongr_inv_app_app,
    Scheme.Modules.restrictFunctorCongr_hom_app_app,
    Scheme.Modules.restrictFunctorComp_hom_app_app,
    Scheme.Modules.restrictFunctorComp_inv_app_app, restrictFunctor_map_app]
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (presheaf_map_comp₂ A _ _ a))).trans ?_
  exact congrArg (A.presheaf.map a ≫ ·) (congrArg (φ.app (X.homOfLE hV ''ᵁ U) ≫ ·)
    (presheaf_map_comp₂ B _ _ b))

/-- The map on sections of a morphism of restrictions is that of its restriction. -/
lemma localApp_restrictLocal {V W : X.Opens}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι) (hV : V ≤ W) :
    localApp φ V hV = localApp (restrictLocal φ hV) V le_rfl := by
  have himg : W.ι ''ᵁ (X.homOfLE hV ''ᵁ (V.ι ⁻¹ᵁ V)) = V.ι ''ᵁ (V.ι ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_image]
    simp only [Scheme.homOfLE_ι]
  rw [localApp, localApp, restrictLocal_app φ hV (V.ι ⁻¹ᵁ V) (eqToHom himg).op
    (eqToHom himg.symm).op]
  have hU : W.ι ⁻¹ᵁ V = X.homOfLE hV ''ᵁ (V.ι ⁻¹ᵁ V) := by
    rw [Scheme.Opens.ι_preimage_self, ← Scheme.opensRange_homOfLE hV]
    simp
  exact (conj_app_eq₃ φ (homOfLE (le_of_eq hU)) _ _ _ _ _ _).symm

/-- A section of a module on `V` is determined by its restrictions to the `V ⊓ W i`. -/
lemma section_eq_of_cover {ι : Type*} {W : ι → X.Opens} (hW : ⨆ i, W i = ⊤) {V : X.Opens}
    (s t : ToType Γ(B, V))
    (h : ∀ i, B.presheaf.map (homOfLE (inf_le_left : V ⊓ W i ≤ V)).op s =
      B.presheaf.map (homOfLE (inf_le_left : V ⊓ W i ≤ V)).op t) : s = t := by
  refine B.isSheaf.section_ext (U := op V) ?_
  intro x hx
  have hx' : x ∈ (⨆ i, W i : X.Opens) := hW ▸ trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx'
  exact ⟨V ⊓ W i, inf_le_left, ⟨hx, hi⟩, h i⟩

/-- Morphisms over the members of an open covering that agree on the opens contained in two members
glue to a map of sets on the sections over every open. -/
private theorem exists_natural_of_localHoms {ι : Type*} {W : ι → X.Opens} (hW : ⨆ i, W i = ⊤)
    (φ : ∀ i, Scheme.Modules.restrict A (W i).ι ⟶ Scheme.Modules.restrict B (W i).ι)
    (hφ : ∀ i j (V : X.Opens) (hVi : V ≤ W i) (hVj : V ≤ W j),
      localApp (φ i) V hVi = localApp (φ j) V hVj) :
    ∃ g : ∀ V : (X.Opens)ᵒᵖ, ToType Γ(A, V.unop) → ToType Γ(B, V.unop),
      (∀ {V V' : (X.Opens)ᵒᵖ} (f : V ⟶ V') (s : ToType Γ(A, V.unop)),
        g V' (A.presheaf.map f s) = B.presheaf.map f (g V s)) ∧
      ∀ i (V : X.Opens) (hV : V ≤ W i) (s : ToType Γ(A, V)),
        g (op V) s = localApp (φ i) V hV s := by
  obtain ⟨ψ, hψ, -⟩ := TopCat.Sheaf.existsUnique_hom_of_localHom W hW (typeSheaf A)
    (typeSheaf B) (fun i ↦ localSheafHom (φ i))
    (fun i j V hVi hVj ↦ funext fun s ↦ ConcreteCategory.congr_hom (hφ i j V hVi hVj) s)
  exact ⟨fun V ↦ ψ.1.app V, fun f s ↦ NatTrans.naturality_apply ψ.1 f s,
    fun i V hV s ↦ congrFun (hψ i V hV) s⟩

/-- Morphisms from `A` to `B` over the members of an open covering of `X` that agree on the opens
contained in two members are the restrictions of a morphism `A ⟶ B`. -/
theorem exists_hom_of_localHoms {ι : Type*} {W : ι → X.Opens} (hW : ⨆ i, W i = ⊤)
    (φ : ∀ i, Scheme.Modules.restrict A (W i).ι ⟶ Scheme.Modules.restrict B (W i).ι)
    (hφ : ∀ i j (V : X.Opens) (hVi : V ≤ W i) (hVj : V ≤ W j),
      localApp (φ i) V hVi = localApp (φ j) V hVj) :
    ∃ ψ : A ⟶ B, ∀ i, (Scheme.Modules.restrictFunctor (W i).ι).map ψ = φ i := by
  obtain ⟨g, hgnat, hg⟩ := exists_natural_of_localHoms hW φ hφ
  have key : ∀ (i : ι) (V : (X.Opens)ᵒᵖ) (s : ToType Γ(A, V.unop)),
      B.presheaf.map (homOfLE (inf_le_left : V.unop ⊓ W i ≤ V.unop)).op (g V s) =
        localApp (φ i) (V.unop ⊓ W i) inf_le_right
          (A.presheaf.map (homOfLE (inf_le_left : V.unop ⊓ W i ≤ V.unop)).op s) :=
    fun i V s ↦ (hgnat _ s).symm.trans (hg i _ inf_le_right _)
  have hadd : ∀ (V : (X.Opens)ᵒᵖ) (s t : ToType Γ(A, V.unop)),
      g V (s + t) = g V s + g V t := by
    intro V s t
    refine section_eq_of_cover hW _ _ fun i ↦ ?_
    simp only [map_add, key i V]
  have hsmul : ∀ (V : (X.Opens)ᵒᵖ) (r : ToType Γ(X, V.unop)) (s : ToType Γ(A, V.unop)),
      g V (r • s) = r • g V s := by
    intro V r s
    refine section_eq_of_cover hW _ _ fun i ↦ ?_
    simp only [Scheme.Modules.map_smul, key i V, localApp_smul]
  let ψ : A ⟶ B := ⟨PresheafOfModules.homMk
    { app := fun V ↦ AddCommGrpCat.ofHom (AddMonoidHom.mk' (g V) (hadd V))
      naturality := fun V V' f ↦ by
        ext s
        exact hgnat f s } hsmul⟩
  refine ⟨ψ, fun i ↦ Scheme.Modules.hom_ext _ _ fun U ↦
    (restrictFunctor_map_app (W i).ι _ U).trans ?_⟩
  have hψ : ∀ (V : X.Opens) (hV : V ≤ W i), ψ.app V = localApp (φ i) V hV :=
    fun V hV ↦ ConcreteCategory.hom_ext _ _ (hg i V hV)
  rw [hψ _ (Scheme.Opens.ι_image_le (W i) U), localApp_image]
  simp only [Scheme.Modules.restrictAppIso, Iso.refl_inv, Iso.refl_hom]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The restriction of `restrictHomOfPullbackHom W.ι θ` to `V ≤ W` is
`restrictHomOfPullbackHom V.ι` of the pullback of `θ`. -/
lemma restrictLocal_restrictHomOfPullbackHom {V W : X.Opens} (hV : V ≤ W)
    (θ : (Scheme.Modules.pullback W.ι).obj A ⟶ (Scheme.Modules.pullback W.ι).obj B) :
    restrictLocal (restrictHomOfPullbackHom W.ι θ) hV =
      restrictHomOfPullbackHom V.ι
        (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := modulePullbackPseudofunctor)
          θ (X.homOfLE hV) V.ι V.ι (Scheme.homOfLE_ι X hV) (Scheme.homOfLE_ι X hV)) :=
  (restrictHomOfPullbackHom_pullHom _ _ _ (Scheme.homOfLE_ι X hV) θ).symm

/-- For a covering of `X` by opens, morphisms `A ⟶ B` correspond to morphisms of the descent
data. -/
theorem bijective_toDescentData_map_opens {ι : Type*} (W : ι → X.Opens) (hW : ⨆ i, W i = ⊤) :
    Function.Bijective ((modulePullbackPseudofunctor.toDescentData
      (fun i ↦ (W i).ι)).map : (A ⟶ B) → _) := by
  have hcov : ∀ x : X, ∃ i, x ∈ W i := by
    intro x
    have hx : x ∈ (⨆ i, W i : X.Opens) := hW ▸ trivial
    exact TopologicalSpace.Opens.mem_iSup.mp hx
  refine ⟨fun ψ₁ ψ₂ h ↦ ?_, fun D ↦ ?_⟩
  · refine DCAG.AlgebraicGeometry.ModuleLimits.hom_ext_of_restrict_cover W hcov fun i ↦ ?_
    refine DCAG.AlgebraicGeometry.ModuleLimits.map_eq_of_natIso
      (Scheme.Modules.restrictFunctorIsoPullback (W i).ι).symm ?_
    exact congrFun (congrArg Pseudofunctor.DescentData.Hom.hom h) i
  · have hc : ∀ i j (V : X.Opens) (hVi : V ≤ W i) (hVj : V ≤ W j),
        localApp (restrictHomOfPullbackHom (W i).ι (D.hom i)) V hVi =
          localApp (restrictHomOfPullbackHom (W j).ι (D.hom j)) V hVj := by
      intro i j V hVi hVj
      have hcompat := ((Pseudofunctor.DescentData.subtypeCompatibleHomEquiv
        modulePullbackPseudofunctor (fun i ↦ (W i).ι)).symm D).property i j (Over.mk V.ι)
        (Over.homMk (X.homOfLE hVi) (Scheme.homOfLE_ι X hVi))
        (Over.homMk (X.homOfLE hVj) (Scheme.homOfLE_ι X hVj))
        (by apply Over.OverMorphism.ext; simp)
      rw [localApp_restrictLocal _ hVi, localApp_restrictLocal _ hVj]
      refine (congrArg (fun k ↦ localApp k V le_rfl)
          (restrictLocal_restrictHomOfPullbackHom hVi (D.hom i))).trans
        (Eq.trans ?_ (congrArg (fun k ↦ localApp k V le_rfl)
          (restrictLocal_restrictHomOfPullbackHom hVj (D.hom j))).symm)
      exact congrArg (fun k ↦ localApp (restrictHomOfPullbackHom V.ι k) V le_rfl) hcompat
    obtain ⟨ψ, hψ⟩ := exists_hom_of_localHoms hW _ hc
    refine ⟨ψ, Pseudofunctor.DescentData.hom_ext fun i ↦ ?_⟩
    refine restrictHomOfPullbackHom_injective (W i).ι ?_
    exact (restrictHomOfPullbackHom_map (W i).ι ψ).trans (hψ i)

end Gluing

section Zariski

/-- A family of open immersions generates the same sieve as the inclusions of their images. -/
lemma sieve_generate_opensRange {X : Scheme.{u}} {ι : Type*} {U : ι → Scheme.{u}}
    (u : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (u i)] :
    Sieve.generate (Presieve.ofArrows U u) =
      Sieve.generate (Presieve.ofArrows (fun i ↦ ((u i).opensRange).toScheme)
        (fun i ↦ ((u i).opensRange).ι)) := by
  refine le_antisymm ?_ ?_
  · rw [Sieve.generate_le_iff]
    rintro Y f ⟨i⟩
    exact ⟨_, (u i).isoOpensRange.hom, _, Presieve.ofArrows.mk i,
      Scheme.Hom.isoOpensRange_hom_ι (u i)⟩
  · rw [Sieve.generate_le_iff]
    rintro Y f ⟨i⟩
    exact ⟨_, (u i).isoOpensRange.inv, _, Presieve.ofArrows.mk i,
      Scheme.Hom.isoOpensRange_inv_comp (u i)⟩

/-- The pullback pseudofunctor of sheaves of modules satisfies descent of morphisms for every
Zariski covering family. -/
theorem isPrestackFor_zariski (X : Scheme.{u}) (R : Presieve X)
    (hR : R ∈ Scheme.zariskiPrecoverage.{u} X) :
    modulePullbackPseudofunctor.IsPrestackFor R := by
  obtain ⟨ι, U, u, rfl⟩ := R.exists_eq_ofArrows
  have hu : (∀ x : X, ∃ i, x ∈ Set.range (u i)) ∧ ∀ i, IsOpenImmersion (u i) := by simpa using hR
  have := hu.2
  rw [Pseudofunctor.isPrestackFor_iff_of_sieve_eq modulePullbackPseudofunctor
      (sieve_generate_opensRange u),
    Pseudofunctor.isPrestackFor_ofArrows_iff,
    Functor.FullyFaithful.nonempty_iff_map_bijective]
  intro A B
  refine bijective_toDescentData_map_opens (fun i ↦ (u i).opensRange) ?_
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨i, hi⟩ := hu.1 x
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩

/-- Morphisms of sheaves of modules form a prestack for the Zariski topology. -/
instance isPrestack_modulePullbackPseudofunctor :
    modulePullbackPseudofunctor.{u}.IsPrestack Scheme.zariskiTopology.{u} :=
  Pseudofunctor.IsPrestack.of_precoverage isPrestackFor_zariski

/-- For sheaves of modules `M` and `N` on `S`, the presheaf $T \mapsto \operatorname{Hom}(M_T, N_T)$
on schemes over `S` is a sheaf for the Zariski topology. -/
theorem isSheaf_presheafHom_zariski {S : Scheme.{u}} (M N : S.Modules) :
    Presheaf.IsSheaf (Scheme.zariskiTopology.{u}.over S)
      (modulePullbackPseudofunctor.presheafHom M N) :=
  Pseudofunctor.IsPrestack.isSheaf (F := modulePullbackPseudofunctor)
    Scheme.zariskiTopology.{u} M N

end Zariski

end AlgebraicGeometry
