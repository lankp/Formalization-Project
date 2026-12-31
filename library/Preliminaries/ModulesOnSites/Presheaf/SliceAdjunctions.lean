/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/SliceAdjunctions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward

/-!
# The adjoints of restriction of presheaves of modules to a slice

Let `O` be a presheaf of rings on a category and `U` an object. Restriction of presheaves of modules
to the slice over `U` has a left adjoint, extension by zero, and a right adjoint, the direct image.

## Main definitions

* `DCAG.Sites.OverModules.restrictionFunctor`: restriction to the slice over `U`.
* `DCAG.Sites.OverModules.extensionFunctor`: extension by zero, whose sections over `X` are the
  coproduct of the `M(p)` over the morphisms `p : X ⟶ U`.
* `DCAG.Sites.OverModules.directImage`: the direct image, whose sections over `X` are a limit over
  the objects of the slice with a morphism to `X`.
* `DCAG.Sites.OverModules.presheafModuleAdjunctionsOver`: the two adjunctions.

## References

* [Stacks Project, Tag 03EJ](https://stacks.math.columbia.edu/tag/03EJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u w m a

namespace DCAG.Sites.OverModules

variable {C : Type u} [Category.{v} C]

/-- The restriction of a presheaf of rings to the slice category over `U`. -/
abbrev overRingPresheaf (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C) : (Over U)ᵒᵖ ⥤ RingCat.{w} :=
  (Over.forget U).op ⋙ O

/-- Restriction of presheaves of modules along `Over.forget U`, i.e. `j_U^*`. -/
@[stacks 03EJ "`j_U^* : PMod(O) ⥤ PMod(O_U)`"]
abbrev restrictionFunctor (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C) :
    PresheafOfModules.{a, v, u, w} O ⥤
      PresheafOfModules.{a, v, max u v, w} (overRingPresheaf O U) :=
  PresheafOfModules.pushforward₀.{a} (Over.forget U) O

section Extension

variable (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C)
  (M : PresheafOfModules.{a, v, max u v, w} (overRingPresheaf O U))

/-- The family of modules indexed by the maps from `X.unop` to `U`. -/
abbrev extensionSummands (X : Cᵒᵖ) : (X.unop ⟶ U) → ModuleCat.{a, w} (O.obj X) :=
  fun p => M.obj (op (Over.mk p))

variable [UnivLE.{v, a}]

/-- The restriction map of `M` from the summand of `p` to that of `f.unop ≫ p`. -/
noncomputable def extensionSummandRestriction {X Y : Cᵒᵖ} (f : X ⟶ Y) (p : X.unop ⟶ U) :
    extensionSummands O U M X p ⟶
      (ModuleCat.restrictScalars (O.map f).hom).obj
        (extensionSummands O U M Y (f.unop ≫ p)) :=
  M.map (Over.homMk f.unop : Over.mk (f.unop ≫ p) ⟶ Over.mk p).op

/-- The restriction maps of `extensionPresheaf`. -/
noncomputable def extensionRestriction {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (∐ extensionSummands O U M X) ⟶
      (ModuleCat.restrictScalars (O.map f).hom).obj (∐ extensionSummands O U M Y) :=
  Sigma.desc fun p =>
    extensionSummandRestriction O U M f p ≫
      (ModuleCat.restrictScalars (O.map f).hom).map
        (Sigma.ι (extensionSummands O U M Y) (f.unop ≫ p))

/-- `extensionRestriction` precomposed with the inclusion of the summand indexed by `p`. -/
@[reassoc]
lemma ι_comp_extensionRestriction {X Y : Cᵒᵖ} (f : X ⟶ Y) (p : X.unop ⟶ U) :
    Sigma.ι (extensionSummands O U M X) p ≫ extensionRestriction O U M f =
      extensionSummandRestriction O U M f p ≫
        (ModuleCat.restrictScalars (O.map f).hom).map
          (Sigma.ι (extensionSummands O U M Y) (f.unop ≫ p)) :=
  Sigma.ι_comp_desc _ _

/-- `extensionRestriction` on an element of the summand indexed by `p`, with the target
summand index given as any `q` equal to `f.unop ≫ p`. -/
@[simp]
lemma extensionRestriction_ι_apply {X Y : Cᵒᵖ} (f : X ⟶ Y) (p : X.unop ⟶ U)
    (q : Y.unop ⟶ U) (h : f.unop ≫ p = q) (x : M.obj (op (Over.mk p))) :
    extensionRestriction O U M f (Sigma.ι (extensionSummands O U M X) p x) =
      Sigma.ι (extensionSummands O U M Y) q
        (M.restrictₛₗ (Over.homMk f.unop h : Over.mk q ⟶ Over.mk p).op x) := by
  subst q
  exact ConcreteCategory.congr_hom (ι_comp_extensionRestriction O U M f p) x

/-- The presheaf of modules `j_{U!}M`. Its sections over `X` are the direct sum of the sections of
`M` over the arrows `X ⟶ U`. -/
noncomputable def extensionPresheaf : PresheafOfModules.{a, v, u, w} O where
  obj X := ∐ extensionSummands O U M X
  map f := extensionRestriction O U M f
  map_id X := by
    apply Sigma.hom_ext; intro p; ext x
    change extensionRestriction O U M (𝟙 X) (Sigma.ι (extensionSummands O U M X) p x) =
      Sigma.ι (extensionSummands O U M X) p x
    rw [extensionRestriction_ι_apply O U M (𝟙 X) p p (Category.id_comp p)]
    change Sigma.ι (extensionSummands O U M X) p (M.map (𝟙 _) x) = _
    simp
  map_comp {X Y Z} f g := by
    apply Sigma.hom_ext; intro p; ext x
    change extensionRestriction O U M (f ≫ g) (Sigma.ι (extensionSummands O U M X) p x) =
      extensionRestriction O U M g
        (extensionRestriction O U M f (Sigma.ι (extensionSummands O U M X) p x))
    rw [extensionRestriction_ι_apply O U M (f ≫ g) p (g.unop ≫ f.unop ≫ p)
      (Category.assoc _ _ _), extensionRestriction_ι_apply O U M f p (f.unop ≫ p) rfl,
      extensionRestriction_ι_apply O U M g (f.unop ≫ p) (g.unop ≫ f.unop ≫ p) rfl]
    change @Eq (↑(∐ extensionSummands O U M Z)) _ _
    exact congrArg
      (fun t : M.obj (op (Over.mk (g.unop ≫ f.unop ≫ p))) =>
        Sigma.ι (extensionSummands O U M Z) (g.unop ≫ f.unop ≫ p) t)
      (M.map_comp_apply
        (Over.homMk f.unop : Over.mk (f.unop ≫ p) ⟶ Over.mk p).op
        (Over.homMk g.unop : Over.mk (g.unop ≫ f.unop ≫ p) ⟶ Over.mk (f.unop ≫ p)).op x)

/-- The canonical map from `M` to the restriction of `extensionPresheaf M`, given over
`p : X ⟶ U` by the inclusion of the summand indexed by `p`. -/
noncomputable def extensionUnit :
    M ⟶ (restrictionFunctor O U).obj (extensionPresheaf O U M) where
  app A := Sigma.ι (extensionSummands O U M (op A.unop.left)) A.unop.hom
  naturality {A B} f := by
    ext x
    change Sigma.ι (extensionSummands O U M (op B.unop.left)) B.unop.hom
        (M.restrictₛₗ f x) =
      extensionRestriction O U M f.unop.left.op
        (Sigma.ι (extensionSummands O U M (op A.unop.left)) A.unop.hom x)
    exact (extensionRestriction_ι_apply O U M f.unop.left.op A.unop.hom B.unop.hom
      (Over.w f.unop) ..).symm

/-- The map `M ⟶ j_U^* N` determined by a map `j_{U!} M ⟶ N`. -/
noncomputable def extensionHomForward {N : PresheafOfModules.{a, v, u, w} O}
    (α : extensionPresheaf O U M ⟶ N) : M ⟶ (restrictionFunctor O U).obj N :=
  extensionUnit O U M ≫ (restrictionFunctor O U).map α

/-- The component of a morphism from `M` to the restriction of `N`, at an object `p` of the slice.
-/
noncomputable def extensionDescComponent {N : PresheafOfModules.{a, v, u, w} O}
    (α : M ⟶ (restrictionFunctor O U).obj N) (X : Cᵒᵖ) (p : X.unop ⟶ U) :
    extensionSummands O U M X p ⟶ N.obj X :=
  α.app (op (Over.mk p))

/-- The naturality square for the map out of the direct sum determined by `α`, stated for
`extensionRestriction` so that every coproduct in it carries the same instance. -/
lemma extensionRestriction_comp_desc {N : PresheafOfModules.{a, v, u, w} O}
    (α : M ⟶ (restrictionFunctor O U).obj N) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    extensionRestriction O U M f ≫
        (ModuleCat.restrictScalars (O.map f).hom).map
          (Sigma.desc (extensionDescComponent O U M α Y)) =
      Sigma.desc (extensionDescComponent O U M α X) ≫ N.map f := by
  refine Sigma.hom_ext _ _ fun p => ?_
  rw [ι_comp_extensionRestriction_assoc, ← Functor.map_comp, Sigma.ι_comp_desc,
    Sigma.ι_comp_desc_assoc]
  exact α.naturality _

/-- The map `j_{U!} M ⟶ N` determined by a map `M ⟶ j_U^* N`. -/
noncomputable def extensionHomBackward {N : PresheafOfModules.{a, v, u, w} O}
    (α : M ⟶ (restrictionFunctor O U).obj N) : extensionPresheaf O U M ⟶ N where
  app X := Sigma.desc (extensionDescComponent O U M α X)
  naturality {_ _} f := extensionRestriction_comp_desc O U M α f

/-- `extensionHomBackward` precomposed with the inclusion of the summand indexed by `p`. -/
lemma ι_comp_extensionHomBackward {N : PresheafOfModules.{a, v, u, w} O}
    (α : M ⟶ (restrictionFunctor O U).obj N) (X : Cᵒᵖ) (p : X.unop ⟶ U) :
    Sigma.ι (extensionSummands O U M X) p ≫ (extensionHomBackward O U M α).app X =
      α.app (op (Over.mk p)) :=
  Sigma.ι_comp_desc _ _

/-- Extension by zero is left adjoint to restriction, in hom-set form. -/
noncomputable def extensionHomEquiv (N : PresheafOfModules.{a, v, u, w} O) :
    (extensionPresheaf O U M ⟶ N) ≃ (M ⟶ (restrictionFunctor O U).obj N) where
  toFun := extensionHomForward O U M
  invFun := extensionHomBackward O U M
  left_inv α := by
    apply PresheafOfModules.hom_ext; intro X
    apply Sigma.hom_ext; intro p
    exact (ι_comp_extensionHomBackward ..)
  right_inv α := PresheafOfModules.hom_ext fun A =>
    ι_comp_extensionHomBackward O U M α (op A.unop.left) A.unop.hom

/-- The bijection `extensionHomEquiv` is natural in the target presheaf. -/
lemma extensionHomEquiv_naturality (N N' : PresheafOfModules.{a, v, u, w} O) (g : N ⟶ N')
    (h : extensionPresheaf O U M ⟶ N) :
    extensionHomEquiv O U M N' (h ≫ g) =
      extensionHomEquiv O U M N h ≫ (restrictionFunctor O U).map g := by
  change extensionUnit O U M ≫ (restrictionFunctor O U).map (h ≫ g) =
    (extensionUnit O U M ≫ (restrictionFunctor O U).map h) ≫
      (restrictionFunctor O U).map g
  rw [Functor.map_comp, Category.assoc]

end Extension

section ExtensionFunctor

variable (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C) [UnivLE.{v, a}]

/-- Extension by zero of presheaves of modules from the slice over `U`, whose sections over `X` are
the coproduct of the `M(p)` over the morphisms `p : X ⟶ U`. -/
@[stacks 03EJ "`j_{U!} : PMod(O_U) ⥤ PMod(O)`"]
noncomputable def extensionFunctor :
    PresheafOfModules.{a, v, max u v, w} (overRingPresheaf O U) ⥤
      PresheafOfModules.{a, v, u, w} O :=
  Adjunction.leftAdjointOfEquiv (G := restrictionFunctor O U)
    (F_obj := fun M => extensionPresheaf O U M) (e := fun M N => extensionHomEquiv O U M N)
    (fun M N N' g h => extensionHomEquiv_naturality O U M N N' g h)

/-- Extension from the slice category is left adjoint to restriction. -/
@[stacks 03EJ "`j_{U!}` is left adjoint to `j_U^*`"]
noncomputable def extensionFunctorAdjunction :
    extensionFunctor.{v, u, w, a} O U ⊣ restrictionFunctor O U :=
  Adjunction.adjunctionOfEquivLeft _ _

end ExtensionFunctor

section DirectImage

variable (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C)
  (M : PresheafOfModules.{a, v, max u v, w} (overRingPresheaf O U))

/-- The diagram whose limit is the module of sections over `X` of the direct image of `M`. -/
noncomputable def directImageDiagram (X : Cᵒᵖ) :
    StructuredArrow X (Over.forget U).op ⥤ ModuleCat.{a, w} (O.obj X) where
  obj i := (ModuleCat.restrictScalars (O.map i.hom).hom).obj (M.obj i.right)
  map {i j} g := by
    let : Module (O.obj X) (M.obj i.right) := Module.compHom _ (O.map i.hom).hom
    let : Module (O.obj X) (M.obj j.right) := Module.compHom _ (O.map j.hom).hom
    have h (r : O.obj X) : O.map ((Over.forget U).op.map g.right) (O.map i.hom r) =
        O.map j.hom r := by
      rw [← RingCat.comp_apply, ← O.map_comp, StructuredArrow.w g]
    exact ModuleCat.ofHom
      { toFun := M.map g.right
        map_add' := map_add _
        map_smul' := fun r x ↦ (M.map_smul g.right _ x).trans
          (congrArg (· • M.map g.right x) (h r)) }
  map_id i := ModuleCat.hom_ext (LinearMap.ext fun x ↦
    ConcreteCategory.congr_hom (M.map_id i.right) x)
  map_comp g h := by
    ext x
    change M.map (g.right ≫ h.right) x = M.map h.right (M.map g.right x)
    exact PresheafOfModules.map_comp_apply _ _ _ _

variable [UnivLE.{max u v, a}]

/-- The sections of `j_{U*} M` over `X`. -/
noncomputable abbrev directImageFiberValue (X : Cᵒᵖ) : ModuleCat.{a, w} (O.obj X) :=
  limit (directImageDiagram O U M X)

end DirectImage

section IndexMap

variable (U : C)

/-- Reindexing the comma categories along `f : X ⟶ Y` in `Cᵒᵖ`. -/
def directImageIndexMap {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    StructuredArrow Y (Over.forget U).op ⥤ StructuredArrow X (Over.forget U).op where
  obj i := StructuredArrow.mk (f ≫ i.hom)
  map {i j} g := StructuredArrow.homMk g.right (by
    simpa only [StructuredArrow.mk, StructuredArrow.hom, Category.assoc] using
      congrArg (fun k => f ≫ k) g.w)

/-- The index object attached to an object of `C/U` by the identity. -/
def directImageIdentityIndex (A : (Over U)ᵒᵖ) :
    StructuredArrow (op A.unop.left) (Over.forget U).op :=
  StructuredArrow.mk (Y := A) (𝟙 (op A.unop.left))

end IndexMap

section Comparison

variable (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C)
  (M : PresheafOfModules.{a, v, max u v, w} (overRingPresheaf O U))

/-- At an index `i` over `Y`, reindexing the diagram along `f : X ⟶ Y` is restriction of scalars
along `O.map f`. -/
noncomputable def directImageComparisonIso {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (i : StructuredArrow Y (Over.forget U).op) :
    (directImageDiagram O U M X).obj ((directImageIndexMap U f).obj i) ≅
      (ModuleCat.restrictScalars (O.map f).hom).obj
        ((directImageDiagram O U M Y).obj i) :=
  ModuleCat.restrictScalarsComp'App (O.map f).hom (O.map i.hom).hom
    (O.map (f ≫ i.hom)).hom (congrArg RingCat.Hom.hom (O.map_comp f i.hom))
    (M.obj i.right)

/-- Reindexing the diagram along `f` is restriction of scalars along `O.map f`, naturally in
the index. -/
noncomputable def directImageDiagramIso {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    directImageIndexMap U f ⋙ directImageDiagram O U M X ≅
      directImageDiagram O U M Y ⋙ ModuleCat.restrictScalars (O.map f).hom :=
  NatIso.ofComponents (directImageComparisonIso O U M f) (by
    intro i j g
    ext x
    rfl)

variable [UnivLE.{max u v, a}]

/-- The cone exhibiting `directImageFiberValue O U M X` over the reindexed diagram. -/
noncomputable def directImageMapCone {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    Cone (directImageDiagram O U M Y ⋙
      ModuleCat.restrictScalars (O.map f).hom) where
  pt := directImageFiberValue O U M X
  π :=
    { app := fun i => limit.π (directImageDiagram O U M X)
        ((directImageIndexMap U f).obj i) ≫ (directImageDiagramIso O U M f).hom.app i
      naturality := by
        intro i j g
        have hnat := (directImageDiagramIso O U M f).hom.naturality g
        simp only [Functor.const_obj_map]
        rw [← limit.w (directImageDiagram O U M X) ((directImageIndexMap U f).map g),
          Category.assoc, Category.assoc]
        exact congrArg (fun k => limit.π (directImageDiagram O U M X)
          ((directImageIndexMap U f).obj i) ≫ k) hnat }

/-- The restriction maps of `j_{U*} M`. -/
noncomputable def directImageMap {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    directImageFiberValue O U M X ⟶
      (ModuleCat.restrictScalars (O.map f).hom).obj (directImageFiberValue O U M Y) := by
  let σ := (O.map f).hom
  let D := directImageDiagram O U M Y
  let : PreservesLimit D (ModuleCat.restrictScalars σ) :=
    ModuleCat.preservesLimit_restrictScalars σ D
  exact limit.lift (D ⋙ ModuleCat.restrictScalars σ) (directImageMapCone O U M f) ≫
    (preservesLimitIso (ModuleCat.restrictScalars σ) D).inv

/-- `directImageMap` followed by a projection of the target limit is a projection of the
source limit, at the reindexed object. -/
@[reassoc]
lemma directImageMap_comp_π {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (i : StructuredArrow Y (Over.forget U).op) :
    directImageMap O U M f ≫
        (ModuleCat.restrictScalars (O.map f).hom).map
          (limit.π (directImageDiagram O U M Y) i) =
      limit.π (directImageDiagram O U M X) ((directImageIndexMap U f).obj i) ≫
        (directImageComparisonIso O U M f i).hom := by
  let σ := (O.map f).hom
  let D := directImageDiagram O U M Y
  let : PreservesLimit D (ModuleCat.restrictScalars σ) :=
    ModuleCat.preservesLimit_restrictScalars σ D
  change (limit.lift (D ⋙ ModuleCat.restrictScalars σ) (directImageMapCone O U M f) ≫
      (preservesLimitIso (ModuleCat.restrictScalars σ) D).inv) ≫
      (ModuleCat.restrictScalars σ).map (limit.π D i) = _
  rw [Category.assoc, preservesLimitIso_inv_π]
  exact (limit.lift_π ..)

/-- `directImageMap` read on elements through the projections. -/
lemma directImageMap_projection {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (i : StructuredArrow Y (Over.forget U).op) (x : directImageFiberValue O U M X) :
    (limit.π (directImageDiagram O U M Y) i).hom ((directImageMap O U M f).hom x) =
      (limit.π (directImageDiagram O U M X)
        ((directImageIndexMap U f).obj i)).hom x := by
  exact ConcreteCategory.congr_hom (directImageMap_comp_π O U M f i) x

/-- The projections of the limit at two equal arrows with the same target agree. -/
private lemma limit_π_mk_congr {X : Cᵒᵖ} {A : (Over U)ᵒᵖ} {a b : X ⟶ (Over.forget U).op.obj A}
    (h : a = b) (x : directImageFiberValue O U M X) :
    (((limit.π (directImageDiagram O U M X) (StructuredArrow.mk a)).hom x : _) : M.obj A) =
      (limit.π (directImageDiagram O U M X) (StructuredArrow.mk b)).hom x := by
  subst h
  rfl

end Comparison

section Presheaf

variable (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C) [UnivLE.{max u v, a}]
  (M : PresheafOfModules.{a, v, max u v, w} (overRingPresheaf O U))

/-- The presheaf of modules `j_{U*}M`. Its sections over `X` are the limit of `M` over the objects
of the slice under `X`. -/
noncomputable def directImagePresheaf : PresheafOfModules.{a, v, u, w} O where
  obj X := directImageFiberValue O U M X
  map f := directImageMap O U M f
  map_id X := by
    apply ModuleCat.hom_ext
    ext x
    apply Limits.Concrete.limit_ext (directImageDiagram O U M X)
    intro i
    exact (directImageMap_projection O U M (𝟙 X) i x).trans
      (limit_π_mk_congr O U M (Category.id_comp i.hom) x)
  map_comp {X Y Z} f g := by
    apply ModuleCat.hom_ext
    ext x
    apply Limits.Concrete.limit_ext (directImageDiagram O U M Z)
    intro i
    refine (directImageMap_projection O U M (f ≫ g) i x).trans ?_
    refine (limit_π_mk_congr O U M (Category.assoc f g i.hom) x).trans ?_
    exact ((directImageMap_projection O U M g i ((directImageMap O U M f).hom x)).trans
      (directImageMap_projection O U M f ((directImageIndexMap U g).obj i) x)).symm

end Presheaf

section Functor

variable (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C) [UnivLE.{max u v, a}]
  {M N P : PresheafOfModules.{a, v, max u v, w} (overRingPresheaf O U)}

/-- A morphism of presheaves of modules on `C/U` induces a morphism of the diagrams whose
limits are the sections of the direct images. -/
noncomputable def directImageDiagramMap (α : M ⟶ N) (X : Cᵒᵖ) :
    directImageDiagram O U M X ⟶ directImageDiagram O U N X where
  app i := (ModuleCat.restrictScalars (O.map i.hom).hom).map (α.app i.right)
  naturality := by
    intro i j g
    ext x
    change (α.app j.right).hom ((M.map g.right).hom x) =
      (N.map g.right).hom ((α.app i.right).hom x)
    exact PresheafOfModules.naturality_apply α g.right x

/-- The cone used to define `directImageMapOnModules`. -/
noncomputable def directImageMapOnModulesCone (α : M ⟶ N) (X : Cᵒᵖ) :
    Cone (directImageDiagram O U N X) where
  pt := directImageFiberValue O U M X
  π :=
    { app := fun i => limit.π (directImageDiagram O U M X) i ≫
        (directImageDiagramMap O U α X).app i
      naturality := by
        intro i j g
        simp only [Functor.const_obj_map]
        rw [← limit.w (directImageDiagram O U M X) g, Category.assoc,
          (directImageDiagramMap O U α X).naturality g, ← Category.assoc]
        cat_disch }

/-- The map on sections of the direct images induced by `α`. -/
noncomputable def directImageMapOnModules (α : M ⟶ N) (X : Cᵒᵖ) :
    directImageFiberValue O U M X ⟶ directImageFiberValue O U N X :=
  limit.lift (directImageDiagram O U N X) (directImageMapOnModulesCone O U α X)

/-- `directImageMapOnModules` followed by the projection at `i` is the projection at `i`
followed by `α` at the object indexed by `i`. -/
@[reassoc]
lemma directImageMapOnModules_comp_π (α : M ⟶ N) (X : Cᵒᵖ)
    (i : StructuredArrow X (Over.forget U).op) :
    directImageMapOnModules O U α X ≫ limit.π (directImageDiagram O U N X) i =
      limit.π (directImageDiagram O U M X) i ≫ (directImageDiagramMap O U α X).app i :=
  limit.lift_π (directImageMapOnModulesCone O U α X) i

/-- `directImageMapOnModules` read on elements through the projections: it is `α` at the
object of `C/U` indexed by `i`. -/
lemma directImageMapOnModules_projection (α : M ⟶ N) (X : Cᵒᵖ)
    (i : StructuredArrow X (Over.forget U).op) (x : directImageFiberValue O U M X) :
    (limit.π (directImageDiagram O U N X) i).hom
        ((directImageMapOnModules O U α X).hom x) =
      (α.app i.right).hom ((limit.π (directImageDiagram O U M X) i).hom x) :=
  ConcreteCategory.congr_hom (directImageMapOnModules_comp_π O U α X i) x

/-- The naturality square of `directImageMapOnModules` in the object of `C`. -/
lemma directImageMap_comp_mapOnModules (α : M ⟶ N) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    directImageMap O U M f ≫
        (ModuleCat.restrictScalars (O.map f).hom).map
          (directImageMapOnModules O U α Y) =
      directImageMapOnModules O U α X ≫ directImageMap O U N f := by
  apply ModuleCat.hom_ext
  ext x
  apply Limits.Concrete.limit_ext (directImageDiagram O U N Y)
  intro i
  change (limit.π (directImageDiagram O U N Y) i).hom
      ((directImageMapOnModules O U α Y).hom ((directImageMap O U M f).hom x)) =
    (limit.π (directImageDiagram O U N Y) i).hom
      ((directImageMap O U N f).hom ((directImageMapOnModules O U α X).hom x))
  rw [directImageMapOnModules_projection O U α Y i ((directImageMap O U M f).hom x),
    directImageMap_projection O U M f i x,
    directImageMap_projection O U N f i ((directImageMapOnModules O U α X).hom x)]
  exact (directImageMapOnModules_projection O U α X ((directImageIndexMap U f).obj i) x).symm

end Functor

section FunctorDef

variable (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C) [UnivLE.{max u v, a}]

/-- The direct-image functor `j_{U*}` on presheaves of modules. -/
@[stacks 03EJ "`j_{U*} : PMod(O_U) ⥤ PMod(O)`"]
noncomputable def directImage :
    PresheafOfModules.{a, v, max u v, w} (overRingPresheaf O U) ⥤
      PresheafOfModules.{a, v, u, w} O where
  obj M := directImagePresheaf O U M
  map {M N} α :=
    { app := fun X => directImageMapOnModules O U α X
      naturality := fun {_ _} f => directImageMap_comp_mapOnModules O U α f }
  map_id M := by
    refine PresheafOfModules.hom_ext fun X ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
      Limits.Concrete.limit_ext (directImageDiagram O U M X) _ _ fun i ↦ ?_)
    change (limit.π (directImageDiagram O U M X) i).hom
        ((directImageMapOnModules O U (𝟙 M) X).hom x) =
      (limit.π (directImageDiagram O U M X) i).hom x
    exact (directImageMapOnModules_projection O U (𝟙 M) X i x)
  map_comp {M N P} α β := by
    refine PresheafOfModules.hom_ext fun X ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
      Limits.Concrete.limit_ext (directImageDiagram O U P X) _ _ fun i ↦ ?_)
    change (limit.π (directImageDiagram O U P X) i).hom
        ((directImageMapOnModules O U (α ≫ β) X).hom x) =
      (limit.π (directImageDiagram O U P X) i).hom
        ((directImageMapOnModules O U β X).hom ((directImageMapOnModules O U α X).hom x))
    refine (directImageMapOnModules_projection O U (α ≫ β) X i x).trans
      ((directImageMapOnModules_projection O U β X i _).trans ?_).symm
    exact congrArg _ (directImageMapOnModules_projection O U α X i x)

end FunctorDef

section Adjunction

variable (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C) [UnivLE.{max u v, a}]

variable {M : PresheafOfModules.{a, v, u, w} O}
  {N : PresheafOfModules.{a, v, max u v, w} (overRingPresheaf O U)}

/-- Transporting an element of the limit along a map of index objects. -/
lemma limit_π_map_apply {X : Cᵒᵖ} {i j : StructuredArrow X (Over.forget U).op} (δ : i ⟶ j)
    (z : directImageFiberValue O U N X) :
    ((directImageDiagram O U N X).map δ).hom
        ((limit.π (directImageDiagram O U N X) i).hom z) =
      (limit.π (directImageDiagram O U N X) j).hom z := by
  exact ConcreteCategory.congr_hom (limit.w (directImageDiagram O U N X) δ) z

omit [UnivLE.{max u v, a}] in
/-- The component of a morphism from the restriction of `M` to `N`, at the object of the slice of
the index `i`. -/
noncomputable def coneComponent (η : (restrictionFunctor O U).obj M ⟶ N) {X : Cᵒᵖ}
    (i : StructuredArrow X (Over.forget U).op) :
    M.obj ((Over.forget U).op.obj i.right) ⟶ N.obj i.right :=
  η.app i.right

omit [UnivLE.{max u v, a}] in
/-- The value of the cone of `η` at the index `i` on an element. -/
noncomputable def coneApply (η : (restrictionFunctor O U).obj M ⟶ N) {X : Cᵒᵖ}
    (i : StructuredArrow X (Over.forget U).op) (x : M.obj X) : N.obj i.right :=
  (coneComponent O U η i).hom ((M.map i.hom).hom x)

/-- The cone over the direct-image diagram determined by a map `j_U^* M ⟶ N`. -/
noncomputable def directImageConeFromHom (η : (restrictionFunctor O U).obj M ⟶ N) (X : Cᵒᵖ) :
    Cone (directImageDiagram O U N X) where
  pt := M.obj X
  π :=
    { app := fun i => M.map i.hom ≫
        (ModuleCat.restrictScalars (O.map i.hom).hom).map (coneComponent O U η i)
      naturality := by
        intro i j g
        ext x
        change (coneComponent O U η j).hom ((M.map j.hom).hom x) =
          (N.map g.right).hom ((coneComponent O U η i).hom ((M.map i.hom).hom x))
        rw [← StructuredArrow.w g, PresheafOfModules.map_comp_apply]
        exact PresheafOfModules.naturality_apply η g.right _ }

/-- The map from `M(X)` to the sections of the direct image of `N` of a morphism from the
restriction of `M` to `N`. -/
noncomputable def directImageLift (η : (restrictionFunctor O U).obj M ⟶ N) (X : Cᵒᵖ) :
    M.obj X ⟶ directImageFiberValue O U N X :=
  limit.lift (directImageDiagram O U N X) (directImageConeFromHom O U η X)

/-- `directImageLift` followed by the projection at `i` is the leg at `i` of the cone of `η`. -/
@[reassoc]
lemma directImageLift_comp_π (η : (restrictionFunctor O U).obj M ⟶ N) (X : Cᵒᵖ)
    (i : StructuredArrow X (Over.forget U).op) :
    directImageLift O U η X ≫ limit.π (directImageDiagram O U N X) i =
      (directImageConeFromHom O U η X).π.app i :=
  limit.lift_π (directImageConeFromHom O U η X) i

/-- `directImageLift` read on elements through the projection at `i`: it is `coneApply`. -/
lemma directImageLift_π_apply (η : (restrictionFunctor O U).obj M ⟶ N) (X : Cᵒᵖ)
    (i : StructuredArrow X (Over.forget U).op) (x : M.obj X) :
    (limit.π (directImageDiagram O U N X) i).hom ((directImageLift O U η X).hom x) =
      coneApply O U η i x := by
  exact ConcreteCategory.congr_hom (directImageLift_comp_π O U η X i) x

/-- The map `M ⟶ j_{U*} N` determined by a map `j_U^* M ⟶ N`. -/
noncomputable def directImageHomForward (η : (restrictionFunctor O U).obj M ⟶ N) :
    M ⟶ (directImage O U).obj N where
  app X := directImageLift O U η X
  naturality := by
    intro X Y f
    apply ModuleCat.hom_ext
    ext x
    apply Limits.Concrete.limit_ext (directImageDiagram O U N Y)
    intro i
    set y : M.obj Y := (M.map f).hom x with hy
    change (limit.π (directImageDiagram O U N Y) i).hom
        ((directImageLift O U η Y).hom y) =
      (limit.π (directImageDiagram O U N Y) i).hom
        ((directImageMap O U N f).hom ((directImageLift O U η X).hom x))
    rw [directImageMap_projection O U N f i, directImageLift_π_apply,
      directImageLift_π_apply]
    change (coneComponent O U η i).hom ((M.map i.hom).hom y) =
      (coneComponent O U η i).hom ((M.map (f ≫ i.hom)).hom x)
    rw [hy]
    exact congrArg (fun z => (coneComponent O U η i).hom z)
      (M.map_comp_apply f i.hom x).symm

/-- The map `j_U^* M ⟶ N` determined by a map `M ⟶ j_{U*} N`: evaluate at the index given by
the identity. -/
noncomputable def directImageHomBackward (β : M ⟶ (directImage O U).obj N) :
    (restrictionFunctor O U).obj M ⟶ N where
  app A :=
    β.app ((Over.forget U).op.obj A) ≫
      limit.π (directImageDiagram O U N ((Over.forget U).op.obj A))
        (directImageIdentityIndex U A) ≫
      (ModuleCat.restrictScalarsId'App (O.map (𝟙 ((Over.forget U).op.obj A))).hom
        (congrArg RingCat.Hom.hom (O.map_id ((Over.forget U).op.obj A))) (N.obj A)).hom
  naturality := by
    intro A B f
    apply ModuleCat.hom_ext
    ext x
    set f₀ : (Over.forget U).op.obj A ⟶ (Over.forget U).op.obj B :=
      (Over.forget U).op.map f with hf₀
    set z : directImageFiberValue O U N ((Over.forget U).op.obj A) :=
      (β.app ((Over.forget U).op.obj A)).hom x with hz
    change (limit.π (directImageDiagram O U N ((Over.forget U).op.obj B))
        (directImageIdentityIndex U B)).hom
        ((β.app ((Over.forget U).op.obj B)).hom ((M.map f₀).hom x)) =
      (N.map f).hom
        ((limit.π (directImageDiagram O U N ((Over.forget U).op.obj A))
          (directImageIdentityIndex U A)).hom z)
    rw [PresheafOfModules.naturality_apply β f₀ x]
    change (limit.π (directImageDiagram O U N ((Over.forget U).op.obj B))
        (directImageIdentityIndex U B)).hom
        ((directImageMap O U N f₀).hom z) = _
    rw [directImageMap_projection O U N f₀ (directImageIdentityIndex U B) z]
    exact (limit_π_map_apply O U
      (StructuredArrow.homMk f (by simp [directImageIdentityIndex,
          directImageIndexMap, hf₀]) :
        directImageIdentityIndex U A ⟶
          (directImageIndexMap U f₀).obj (directImageIdentityIndex U B)) z).symm

/-- `coneApply` for `directImageHomBackward β`: it is `β` followed by the projection at the
index given by the identity. -/
lemma coneApply_directImageHomBackward (β : M ⟶ (directImage O U).obj N) {X : Cᵒᵖ}
    (i : StructuredArrow X (Over.forget U).op) (x : M.obj X) :
    coneApply O U (directImageHomBackward O U β) i x =
      (limit.π (directImageDiagram O U N ((Over.forget U).op.obj i.right))
        (directImageIdentityIndex U i.right)).hom
          ((β.app ((Over.forget U).op.obj i.right)).hom ((M.map i.hom).hom x)) := rfl

/-- Restriction is left adjoint to the direct image, in hom-set form. -/
noncomputable def directImageHomEquiv (M : PresheafOfModules.{a, v, u, w} O)
    (N : PresheafOfModules.{a, v, max u v, w} (overRingPresheaf O U)) :
    ((restrictionFunctor O U).obj M ⟶ N) ≃ (M ⟶ (directImage O U).obj N) where
  toFun := directImageHomForward O U
  invFun := directImageHomBackward O U
  left_inv η := by
    refine PresheafOfModules.hom_ext fun A ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    set y : M.obj ((Over.forget U).op.obj A) := x with hy
    change (limit.π (directImageDiagram O U N ((Over.forget U).op.obj A))
        (directImageIdentityIndex U A)).hom
        ((directImageLift O U η ((Over.forget U).op.obj A)).hom y) = (η.app A).hom y
    rw [directImageLift_π_apply]
    change (η.app A).hom ((M.map (𝟙 ((Over.forget U).op.obj A))).hom y) = _
    simp
  right_inv β := by
    refine PresheafOfModules.hom_ext fun X ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
      Limits.Concrete.limit_ext (directImageDiagram O U N X) _ _ fun i ↦ ?_)
    set zx : directImageFiberValue O U N X := (β.app X).hom x with hzx
    change (limit.π (directImageDiagram O U N X) i).hom
        ((directImageLift O U (directImageHomBackward O U β) X).hom x) =
      (limit.π (directImageDiagram O U N X) i).hom zx
    rw [directImageLift_π_apply, coneApply_directImageHomBackward,
      PresheafOfModules.naturality_apply β i.hom x]
    change (limit.π (directImageDiagram O U N ((Over.forget U).op.obj i.right))
        (directImageIdentityIndex U i.right)).hom
        ((directImageMap O U N i.hom).hom zx) = _
    rw [directImageMap_projection O U N i.hom
      (directImageIdentityIndex U i.right) zx]
    exact limit_π_mk_congr O U N (Category.comp_id i.hom) zx

/-- Restriction along `Over.forget U` is left adjoint to the direct image. -/
@[stacks 03EJ "`j_{U*}` is right adjoint to `j_U^*`"]
noncomputable def restrictionDirectImageAdjunction :
    restrictionFunctor O U ⊣ directImage O U :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N => directImageHomEquiv O U M N
      homEquiv_naturality_left_symm := by
        intro M M' N g h
        apply PresheafOfModules.hom_ext
        intro A
        apply ModuleCat.hom_ext
        ext x
        rfl
      homEquiv_naturality_right := by
        intro M N N' f g
        apply PresheafOfModules.hom_ext
        intro X
        apply ModuleCat.hom_ext
        ext x
        apply Limits.Concrete.limit_ext (directImageDiagram O U N' X)
        intro i
        change (limit.π (directImageDiagram O U N' X) i).hom
            ((directImageLift O U (f ≫ g) X).hom x) =
          (limit.π (directImageDiagram O U N' X) i).hom
            ((directImageMapOnModules O U g X).hom
              ((directImageLift O U f X).hom x))
        rw [directImageLift_π_apply,
          directImageMapOnModules_projection O U g X i,
          directImageLift_π_apply]
        rfl }

end Adjunction

/-- The left and right adjoints of restriction of presheaves of modules from `C` to `C/U`. -/
structure PresheafModuleAdjunctionsOver (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C) where
  /-- Extension from `C/U`, denoted `j_{U!}`. -/
  extension : PresheafOfModules.{max u v m} (overRingPresheaf O U) ⥤
    PresheafOfModules.{max u v m} O
  /-- Direct image from `C/U`, denoted `j_{U*}`. -/
  directImage : PresheafOfModules.{max u v m} (overRingPresheaf O U) ⥤
    PresheafOfModules.{max u v m} O
  /-- Extension is left adjoint to restriction. -/
  extensionRestriction : extension ⊣
    PresheafOfModules.pushforward₀.{max u v m} (Over.forget U) O
  /-- Direct image is right adjoint to restriction. -/
  restrictionDirectImage :
    PresheafOfModules.pushforward₀.{max u v m} (Over.forget U) O ⊣ directImage

/-- Restriction of presheaves of modules to the slice over `U` has the left adjoint
`extensionFunctor` and the right adjoint `directImage`. -/
@[stacks 03EJ "the adjoint triple `j_{U!} ⊣ j_U^* ⊣ j_{U*}`"]
noncomputable def presheafModuleAdjunctionsOver (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C) :
    PresheafModuleAdjunctionsOver.{v, u, w, m} O U where
  extension := extensionFunctor.{v, u, w, max u v m} O U
  directImage := directImage.{v, u, w, max u v m} O U
  extensionRestriction := extensionFunctorAdjunction.{v, u, w, max u v m} O U
  restrictionDirectImage := restrictionDirectImageAdjunction.{v, u, w, max u v m} O U

/-- Restriction of presheaves of modules to a slice is a left adjoint. -/
instance restriction_isLeftAdjoint (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C) :
    (PresheafOfModules.pushforward₀.{max u v m} (Over.forget U) O).IsLeftAdjoint :=
  (presheafModuleAdjunctionsOver.{v, u, w, m} O U).restrictionDirectImage.isLeftAdjoint

/-- Restriction of presheaves of modules to a slice is a right adjoint. -/
instance restriction_isRightAdjoint (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C) :
    (PresheafOfModules.pushforward₀.{max u v m} (Over.forget U) O).IsRightAdjoint :=
  (presheafModuleAdjunctionsOver.{v, u, w, m} O U).extensionRestriction.isRightAdjoint

end DCAG.Sites.OverModules

end
