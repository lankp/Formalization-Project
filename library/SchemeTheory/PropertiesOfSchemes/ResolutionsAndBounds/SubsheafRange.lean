/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/SubsheafRange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.SubsheafGluing

/-!
# Submodules from monomorphisms and from open subschemes

Let `M` be a module on a scheme `X`. A monomorphism `a : A ⟶ M` has a range, which is a submodule of
`M`. A submodule of the restriction of `M` to an open `V` extends to the submodule of the sections
of `M` whose restrictions to `V` lie in it. Two submodules, one given on `W` and one on `V`, are
glued by intersecting such extensions.

## Main definitions

* `DCAG.AlgebraicGeometry.Subsheaf.ofMono`: the range of a monomorphism.
* `DCAG.AlgebraicGeometry.Subsheaf.push`: the extension of a submodule of `M|_V`.
* `DCAG.AlgebraicGeometry.Subsheaf.mod` and `DCAG.AlgebraicGeometry.Subsheaf.modι`: a submodule as a
  module, and its inclusion.
* `DCAG.AlgebraicGeometry.Subsheaf.inclusion`: the inclusion of a submodule in a larger one.
* `DCAG.AlgebraicGeometry.Subsheaf.isoOfMono`: the source of a monomorphism is isomorphic to its
  range.
* `DCAG.AlgebraicGeometry.Subsheaf.pushRestrictIso`: the restriction to `V` of the extension of `N`
  is `N`.

## Main results

* `DCAG.AlgebraicGeometry.Subsheaf.eq_of_res_eq` and `DCAG.AlgebraicGeometry.Subsheaf.exists_glue`:
  the sheaf condition for sections of a module.
* `DCAG.AlgebraicGeometry.Subsheaf.isIso_of_bijective_app`: a morphism of modules that is bijective
  on sections is an isomorphism.
* `DCAG.AlgebraicGeometry.Subsheaf.isIso_restrict_inclusion`: submodules that agree on the opens of
  `W` have isomorphic restrictions to `W`.
* `DCAG.AlgebraicGeometry.Subsheaf.le_push_of_le_image` and
  `DCAG.AlgebraicGeometry.Subsheaf.push_le_of_le_image`: comparison of the extension with a
  submodule of `M`.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.Subsheaf

variable {X : Scheme.{u}} {M A : X.Modules}

/-! ### Sections of a module on a scheme -/

/-- A morphism of modules commutes with restriction of sections. -/
lemma app_res (a : A ⟶ M) {T T' : X.Opens} (h : T' ≤ T) (w : Γ(A, T)) :
    a.app T' (res A h w) = res M h (a.app T w) := by
  have h1 := NatTrans.naturality a.mapPresheaf (homOfLE h).op
  have h2 := congr($h1 w)
  simp only [comp_apply, Scheme.Modules.mapPresheaf_app] at h2
  exact h2

/-- Restriction of sections is semilinear. -/
lemma res_smul (M : X.Modules) {T T' : X.Opens} (h : T' ≤ T) (r : Γ(X, T)) (s : Γ(M, T)) :
    res M h (r • s) = X.presheaf.map (homOfLE h).op r • res M h s :=
  M.map_smul _ r s

/-- A monomorphism of modules is injective on sections. -/
lemma injective_app (a : A ⟶ M) [Mono a] (T : X.Opens) : Function.Injective (a.app T) := by
  have h1 : Mono ((Scheme.Modules.toPresheafOfModules X).map a) :=
    (Scheme.Modules.toPresheafOfModules X).map_mono a
  have h2 : Mono a.val := h1
  exact PresheafOfModules.injective_of_mono a.val (op T)

/-- Two sections over an open that agree on the members of a cover are equal. -/
lemma eq_of_res_eq (M : X.Modules) {T : X.Opens} {ι : Type u} (U : ι → X.Opens)
    (hU : T ≤ iSup U) (hUT : ∀ i, U i ≤ T) {s t : Γ(M, T)}
    (h : ∀ i, res M (hUT i) s = res M (hUT i) t) : s = t := by
  obtain ⟨_, _, huniq⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨M.presheaf, M.isSheaf⟩ U T
    (fun i ↦ homOfLE (hUT i)) hU (fun i ↦ res M (hUT i) s) (by
      intro i j
      change res M (inf_le_left : U i ⊓ U j ≤ U i) (res M (hUT i) s) =
        res M (inf_le_right : U i ⊓ U j ≤ U j) (res M (hUT j) s)
      rw [res_res, res_res])
  rw [huniq s fun _ ↦ rfl, huniq t fun i ↦ (h i).symm]

/-- A compatible family of sections over the members of a cover of `T` comes from a section over
`T`. -/
lemma exists_glue (A : X.Modules) {T : X.Opens} {ι : Type u} (U : ι → X.Opens)
    (hU : T ≤ iSup U) (hUT : ∀ i, U i ≤ T) (sf : ∀ i, Γ(A, U i))
    (cpt : ∀ i j, res A (inf_le_left : U i ⊓ U j ≤ U i) (sf i) =
      res A (inf_le_right : U i ⊓ U j ≤ U j) (sf j)) :
    ∃ w : Γ(A, T), ∀ i, res A (hUT i) w = sf i := by
  obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨A.presheaf, A.isSheaf⟩ U T
    (fun i ↦ homOfLE (hUT i)) hU sf (fun i j ↦ cpt i j)
  exact ⟨g, hg⟩

/-- A morphism of modules that is bijective on sections is an isomorphism. -/
lemma isIso_of_bijective_app (a : A ⟶ M) (h : ∀ T : X.Opens, Function.Bijective (a.app T)) :
    IsIso a := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro T
  rw [ConcreteCategory.isIso_iff_bijective]
  exact h T

/-! ### The range of a monomorphism -/

/-- The sections of `M` over `T` in the image of `a`. -/
noncomputable def rangeObj (a : A ⟶ M) (T : X.Opens) : Submodule Γ(X, T) Γ(M, T) where
  carrier := Set.range (a.app T)
  add_mem' := by
    rintro x y ⟨v, rfl⟩ ⟨w, rfl⟩
    exact ⟨v + w, map_add _ _ _⟩
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' := by
    rintro r x ⟨w, rfl⟩
    exact ⟨r • w, a.app_smul r w⟩

/-- A section lies in the range of `a` if and only if it is the image of a section. -/
lemma mem_rangeObj {a : A ⟶ M} {T : X.Opens} {s : Γ(M, T)} :
    s ∈ rangeObj a T ↔ ∃ w, a.app T w = s := Iff.rfl

/-- For a monomorphism `a`, a section that is locally in the range of `a` lies in the range. -/
lemma mem_rangeObj_of_local (a : A ⟶ M) [Mono a] {T : X.Opens} (s : Γ(M, T))
    (h : ∀ x ∈ T, ∃ (P : X.Opens) (hP : P ≤ T), x ∈ P ∧ res M hP s ∈ rangeObj a P) :
    s ∈ rangeObj a T := by
  classical
  choose! P hPle hxP hmem using h
  let ι : Type u := {x : ↥X // x ∈ T}
  let U : ι → X.Opens := fun i ↦ P i.1
  have hUT : ∀ i, U i ≤ T := fun i ↦ hPle i.1 i.2
  have hU : T ≤ iSup U := fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxP x hx⟩
  have hres : ∀ i, res M (hUT i) s ∈ rangeObj a (U i) := fun i ↦ hmem i.1 i.2
  choose sf hsf using hres
  have cpt : ∀ i j, res A (inf_le_left : U i ⊓ U j ≤ U i) (sf i) =
      res A (inf_le_right : U i ⊓ U j ≤ U j) (sf j) := by
    intro i j
    refine injective_app a (U i ⊓ U j) ?_
    rw [app_res, app_res, hsf i, hsf j]
    rw [res_res, res_res]
  obtain ⟨w, hw⟩ := exists_glue A U hU hUT sf cpt
  refine mem_rangeObj.mpr ⟨w, ?_⟩
  refine eq_of_res_eq M U hU hUT fun i ↦ ?_
  rw [← app_res, hw, hsf i]

/-- The range of a monomorphism of modules, as a submodule of the target. -/
noncomputable def ofMono (a : A ⟶ M) [Mono a] : SheafOfModules.Submodule M where
  obj T := rangeObj a T.unop
  map {T T'} f s hs := by
    obtain ⟨w, hw⟩ := mem_rangeObj.mp hs
    refine mem_rangeObj.mpr ⟨res A (leOfHom f.unop) w, ?_⟩
    exact (app_res a _ w).trans (congrArg _ hw)
  isSheaf := by
    intro T s hs
    rw [Opens.mem_grothendieckTopology] at hs
    refine mem_rangeObj_of_local a s fun x hx ↦ ?_
    obtain ⟨Q, f, hf, hxQ⟩ := hs x hx
    exact ⟨Q, leOfHom f, hxQ, hf⟩

/-! ### Extension of a submodule of a restriction -/

variable (M) in
/-- The action of `r : Γ(Y, W)` on the sections of `M.restrict f` over `W` is that of its image
under `f.appIso W` on the sections of `M`. -/
lemma smul_restrict_eq {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] (W : Y.Opens)
    (r : Γ(Y, W)) : ((M.restrict f).smul r) = M.smul ((f.appIso W).inv r) := by
  have h := Scheme.Modules.smul_restrictAppIso_hom f M W r
  rw [Scheme.Modules.restrictAppIso] at h
  simp only [Iso.refl_hom] at h
  exact End.ext h

/-- A submodule of the restriction of `M` to `V` is stable under the sections of the structure sheaf
of `X`. -/
lemma smul_mem_restrict {V : X.Opens} (N : SheafOfModules.Submodule (M.restrict V.ι))
    (W : V.toScheme.Opens) (r : Γ(X, V.ι ''ᵁ W)) {x : Γ(M, V.ι ''ᵁ W)}
    (hx : x ∈ N.obj (op W)) : r • x ∈ N.obj (op W) := by
  have h1 := (N.obj (op W)).smul_mem ((V.ι.appIso W).hom r) hx
  have h2 : ((M.restrict V.ι).smul ((V.ι.appIso W).hom r)) = M.smul r := by
    rw [smul_restrict_eq]
    congr 1
    exact congr($((V.ι.appIso W).hom_inv_id) r)
  have h3 : ((M.restrict V.ι).smul ((V.ι.appIso W).hom r)).asHom x = r • x := by
    rw [h2]; rfl
  rw [← h3]
  exact h1

/-- The preimage of an open of `X` in the open subscheme `V`. -/
def pre (V T : X.Opens) : V.toScheme.Opens := V.ι ⁻¹ᵁ T

/-- The image of the preimage of `T` in `V` is contained in `T`. -/
lemma image_pre_le (V T : X.Opens) : V.ι ''ᵁ pre V T ≤ T := V.ι.image_preimage_le T

/-- Preimages in `V` are monotone. -/
lemma pre_mono (V : X.Opens) {T T' : X.Opens} (h : T' ≤ T) : pre V T' ≤ pre V T := fun _ hx ↦ h hx

/-- An open contained in `V` is the image of its preimage in `V`. -/
lemma image_pre_eq (V : X.Opens) {T : X.Opens} (h : T ≤ V) : V.ι ''ᵁ pre V T = T := by
  apply Opens.ext
  ext x
  refine ⟨?_, fun hx ↦ ⟨⟨x, h hx⟩, hx, rfl⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact hy

/-- The sections of `M` over `T` whose restriction to `T ⊓ V` lies in `N`. -/
noncomputable def pushObj (V : X.Opens) (N : SheafOfModules.Submodule (M.restrict V.ι))
    (T : X.Opens) : Submodule Γ(X, T) Γ(M, T) where
  carrier := {s | res M (image_pre_le V T) s ∈ N.obj (op (pre V T))}
  add_mem' {x y} hx hy := by
    change res M (image_pre_le V T) (x + y) ∈ N.obj (op (pre V T))
    rw [show res M (image_pre_le V T) (x + y) =
      res M (image_pre_le V T) x + res M (image_pre_le V T) y from map_add _ _ _]
    exact (N.obj (op (pre V T))).add_mem hx hy
  zero_mem' := by
    change res M (image_pre_le V T) (0 : Γ(M, T)) ∈ N.obj (op (pre V T))
    rw [show res M (image_pre_le V T) (0 : Γ(M, T)) = 0 from map_zero _]
    exact (N.obj (op (pre V T))).zero_mem
  smul_mem' r x hx := by
    change res M (image_pre_le V T) (r • x) ∈ N.obj (op (pre V T))
    rw [res_smul]
    exact smul_mem_restrict N (pre V T) _ hx

/-- A section lies in `pushObj V N T` if and only if its restriction to `T ⊓ V` lies in `N`. -/
lemma mem_pushObj {V : X.Opens} {N : SheafOfModules.Submodule (M.restrict V.ι)} {T : X.Opens}
    {s : Γ(M, T)} :
    s ∈ pushObj V N T ↔ res M (image_pre_le V T) s ∈ N.obj (op (pre V T)) := Iff.rfl

/-- The restrictions of the sections in `pushObj V N` lie in `pushObj V N`. -/
lemma mem_pushObj_res (V : X.Opens) (N : SheafOfModules.Submodule (M.restrict V.ι))
    {T T' : X.Opens} (h : T' ≤ T) {s : Γ(M, T)} (hs : s ∈ pushObj V N T) :
    res M h s ∈ pushObj V N T' := by
  refine mem_pushObj.mpr ?_
  have h2 : res M (V.ι.image_mono (pre_mono V h)) (res M (image_pre_le V T) s) ∈
      N.obj (op (pre V T')) := mem_of_le N (pre_mono V h) (mem_pushObj.mp hs)
  rw [res_res] at h2
  rw [res_res]
  exact h2

/-- A section that is locally in `pushObj V N` lies in it. -/
lemma mem_pushObj_of_local (V : X.Opens) (N : SheafOfModules.Submodule (M.restrict V.ι))
    {T : X.Opens} (s : Γ(M, T))
    (h : ∀ x ∈ T, ∃ (P : X.Opens) (hP : P ≤ T), x ∈ P ∧ res M hP s ∈ pushObj V N P) :
    s ∈ pushObj V N T := by
  refine mem_pushObj.mpr (mem_of_local N _ fun y hy ↦ ?_)
  obtain ⟨Q, hQ, hyQ, hmem⟩ := h y.1 hy
  refine ⟨pre V (Q ⊓ T), pre_mono V inf_le_right, ⟨hyQ, hy⟩, ?_⟩
  have h2 := mem_pushObj.mp (mem_pushObj_res V N (inf_le_left : Q ⊓ T ≤ Q) hmem)
  rw [res_res, res_res] at h2
  change res M (V.ι.image_mono (pre_mono V (inf_le_right : Q ⊓ T ≤ T)))
      (res M (image_pre_le V T) s) ∈ N.obj (op (pre V (Q ⊓ T)))
  rw [res_res]
  exact h2

/-- The extension of a submodule `N` of the restriction of `M` to `V`: the submodule of the sections
of `M` whose restriction to `V` lies in `N`. -/
noncomputable def push (V : X.Opens) (N : SheafOfModules.Submodule (M.restrict V.ι)) :
    SheafOfModules.Submodule M where
  obj T := pushObj V N T.unop
  map {T T'} f s hs := mem_pushObj_res V N (leOfHom f.unop) hs
  isSheaf := by
    intro T s hs
    rw [Opens.mem_grothendieckTopology] at hs
    refine mem_pushObj_of_local V N s fun x hx ↦ ?_
    obtain ⟨Q, f, hf, hxQ⟩ := hs x hx
    exact ⟨Q, leOfHom f, hxQ, hf⟩

/-- A section over `T` lies in `push V N` if and only if its restriction to `T ⊓ V` lies in `N`. -/
lemma mem_push_iff (V : X.Opens) (N : SheafOfModules.Submodule (M.restrict V.ι)) {T : X.Opens}
    (s : Γ(M, T)) : s ∈ (push V N).obj (op T) ↔
      res M (image_pre_le V T) s ∈ N.obj (op (pre V T)) := Iff.rfl

/-! ### A submodule as a module, and the inclusion of one submodule into another -/

/-- A morphism of modules that is injective on sections is a monomorphism. -/
lemma mono_of_injective_app (a : A ⟶ M) (h : ∀ T : X.Opens, Function.Injective (a.app T)) :
    Mono a := by
  refine (Scheme.Modules.toPresheafOfModules X).mono_of_mono_map ?_
  exact PresheafOfModules.mono_of_injective (f := a.val) fun T ↦ h T.unop

/-- A submodule of `M`, as a module on `X`. -/
noncomputable def mod (N : SheafOfModules.Submodule M) : X.Modules := N.toSheafOfModules

/-- The inclusion of a submodule in `M`. -/
noncomputable def modι (N : SheafOfModules.Submodule M) : mod N ⟶ M := N.ι

/-- The inclusion maps sections of the module `mod N` to sections in `N`. -/
lemma mem_modι_app (N : SheafOfModules.Submodule M) (T : X.Opens) (x : Γ(mod N, T)) :
    (modι N).app T x ∈ N.obj (op T) := (x : ↥(N.obj (op T))).2

/-- The inclusion of a submodule of `M` into `M` is a monomorphism. -/
instance (N : SheafOfModules.Submodule M) : Mono (modι N) :=
  mono_of_injective_app _ fun _ _ _ hxy ↦ Subtype.val_injective hxy

/-- A section of `M` that lies in `N`, as a section of `mod N`. -/
noncomputable def mkSection (N : SheafOfModules.Submodule M) {T : X.Opens} (s : Γ(M, T))
    (hs : s ∈ N.obj (op T)) : Γ(mod N, T) := (⟨s, hs⟩ : ↥(N.obj (op T)))

/-- The section of `M` underlying `mkSection N s hs` is `s`. -/
lemma modι_app_mkSection (N : SheafOfModules.Submodule M) {T : X.Opens} (s : Γ(M, T))
    (hs : s ∈ N.obj (op T)) : (modι N).app T (mkSection N s hs) = s := rfl

/-- The inclusion of a submodule of `M` in a larger one. -/
noncomputable def inclusion {N N' : SheafOfModules.Submodule M}
    (h : ∀ T : X.Opens, N.obj (op T) ≤ N'.obj (op T)) : mod N ⟶ mod N' :=
  (SheafOfModules.fullyFaithfulForget _).preimage
    (PresheafOfModules.Submodule.homOfLE (N₁ := N.toSubmodule) (N₂ := N'.toSubmodule)
      (fun T ↦ h T.unop))

/-- The inclusion of a submodule in a larger one preserves the underlying section of `M`. -/
lemma inclusion_app {N N' : SheafOfModules.Submodule M}
    (h : ∀ T : X.Opens, N.obj (op T) ≤ N'.obj (op T)) (T : X.Opens) (x : Γ(mod N, T)) :
    (modι N').app T ((inclusion h).app T x) = (modι N).app T x := by
  have hv : (SheafOfModules.forget X.ringCatSheaf).map (inclusion h) =
      PresheafOfModules.Submodule.homOfLE (N₁ := N.toSubmodule) (N₂ := N'.toSubmodule)
        (fun T ↦ h T.unop) :=
    (SheafOfModules.fullyFaithfulForget _).map_preimage _
  change ((SheafOfModules.forget X.ringCatSheaf).map (inclusion h) ≫
    N'.toSubmodule.ι).app (op T) x = _
  exact congr(($hv ≫ N'.toSubmodule.ι).app (op T) x)

/-- The inclusion of a submodule in a larger one is bijective on sections over an open where the two
agree. -/
lemma bijective_inclusion_app {N N' : SheafOfModules.Submodule M}
    (h : ∀ T : X.Opens, N.obj (op T) ≤ N'.obj (op T)) (T : X.Opens)
    (heq : N'.obj (op T) ≤ N.obj (op T)) : Function.Bijective ((inclusion h).app T) := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · refine injective_app (modι N) T ?_
    rw [← inclusion_app h T x, ← inclusion_app h T y, hxy]
  · refine ⟨mkSection N ((modι N').app T y) (heq (mem_modι_app N' T y)), ?_⟩
    refine injective_app (modι N') T ?_
    rw [inclusion_app, modι_app_mkSection]

/-- The restriction of a morphism to `W`, on sections over `T`, is the morphism on sections over the
image of `T`. -/
lemma app_restrict_map {A B : X.Modules} (W : X.Opens) (a : A ⟶ B) (T : W.toScheme.Opens) :
    ((Scheme.Modules.restrictFunctor W.ι).map a).app T = a.app (W.ι ''ᵁ T) := rfl

/-- If two submodules, one contained in the other, agree on the opens contained in `W`, then the
restriction of the inclusion to `W` is an isomorphism. -/
lemma isIso_restrict_inclusion (W : X.Opens) {N N' : SheafOfModules.Submodule M}
    (h : ∀ T : X.Opens, N.obj (op T) ≤ N'.obj (op T))
    (heq : ∀ T : X.Opens, T ≤ W → N'.obj (op T) ≤ N.obj (op T)) :
    IsIso ((Scheme.Modules.restrictFunctor W.ι).map (inclusion h)) := by
  refine isIso_of_bijective_app _ fun T ↦ ?_
  rw [app_restrict_map]
  exact bijective_inclusion_app h (W.ι ''ᵁ T) (heq _ (W.ι_image_le T))

/-! ### The range of a monomorphism is isomorphic to its source -/

/-- The map from the source of a monomorphism to its range, on presheaves of abelian groups. -/
noncomputable def liftAb (a : A ⟶ M) [Mono a] :
    A.presheaf ⟶ (ofMono a).toPresheafOfModules.presheaf where
  app T := AddCommGrpCat.ofHom
    { toFun := fun w ↦ (⟨a.app T.unop w, mem_rangeObj.mpr ⟨w, rfl⟩⟩ : ↥(rangeObj a T.unop))
      map_zero' := Subtype.ext (map_zero (ConcreteCategory.hom (a.app T.unop)))
      map_add' := fun x y ↦ Subtype.ext (map_add (ConcreteCategory.hom (a.app T.unop)) x y) }
  naturality := by
    intro T T' f
    ext w
    exact Subtype.ext (app_res a (leOfHom f.unop) w)

/-- The map from the source of a monomorphism to its range. -/
noncomputable def liftOfMono (a : A ⟶ M) [Mono a] : A ⟶ mod (ofMono a) :=
  (SheafOfModules.fullyFaithfulForget _).preimage
    (PresheafOfModules.homMk (liftAb a) fun _ r m ↦ Subtype.ext (a.app_smul r m))

/-- On sections, the map to the range followed by the inclusion is `a`. -/
lemma liftOfMono_app (a : A ⟶ M) [Mono a] (T : X.Opens) (w : Γ(A, T)) :
    (modι (ofMono a)).app T ((liftOfMono a).app T w) = a.app T w := by
  have hv : (SheafOfModules.forget X.ringCatSheaf).map (liftOfMono a) =
      PresheafOfModules.homMk (liftAb a) (fun _ r m ↦ Subtype.ext (a.app_smul r m)) :=
    (SheafOfModules.fullyFaithfulForget _).map_preimage _
  change ((SheafOfModules.forget X.ringCatSheaf).map (liftOfMono a) ≫
    (ofMono a).toSubmodule.ι).app (op T) w = _
  exact congr(($hv ≫ (ofMono a).toSubmodule.ι).app (op T) w)

/-- The map to the range followed by the inclusion is `a`. -/
lemma liftOfMono_comp (a : A ⟶ M) [Mono a] : liftOfMono a ≫ modι (ofMono a) = a :=
  Scheme.Modules.hom_ext _ _ fun T ↦ by ext w; exact liftOfMono_app a T w

/-- The map from the source of a monomorphism to its range is an isomorphism. -/
instance isIso_liftOfMono (a : A ⟶ M) [Mono a] : IsIso (liftOfMono a) := by
  refine isIso_of_bijective_app _ fun T ↦ ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · refine injective_app a T ?_
    rw [← liftOfMono_app a T x, ← liftOfMono_app a T y, hxy]
  · obtain ⟨w, hw⟩ := mem_modι_app (ofMono a) T y
    refine ⟨w, ?_⟩
    refine injective_app (modι (ofMono a)) T ?_
    rw [liftOfMono_app]
    exact hw

/-- The source of a monomorphism is isomorphic to its range. -/
noncomputable def isoOfMono (a : A ⟶ M) [Mono a] : A ≅ mod (ofMono a) := asIso (liftOfMono a)

/-- The isomorphism with the range is compatible with the maps to `M`. -/
lemma isoOfMono_hom_comp (a : A ⟶ M) [Mono a] :
    (isoOfMono a).hom ≫ modι (ofMono a) = a := liftOfMono_comp a

/-! ### The restriction of an extension -/

/-- Membership in a submodule is invariant under restriction to an equal open. -/
lemma mem_iff_of_eq (N : SheafOfModules.Submodule M) {T T' : X.Opens} (he : T' = T)
    (h : T' ≤ T) (s : Γ(M, T)) : res M h s ∈ N.obj (op T') ↔ s ∈ N.obj (op T) := by
  subst he
  rw [res_self]

/-- The preimage in `V` of the image of an open of `V` is that open. -/
lemma pre_image_eq (V : X.Opens) (W : V.toScheme.Opens) : pre V (V.ι ''ᵁ W) = W := by
  simp [pre]

/-- Over the image of an open `W` of `V`, the sections of `push V N` are those of `N` over `W`. -/
lemma mem_push_iff_image (V : X.Opens) (N : SheafOfModules.Submodule (M.restrict V.ι))
    (W : V.toScheme.Opens) (s : Γ(M, V.ι ''ᵁ W)) :
    s ∈ (push V N).obj (op (V.ι ''ᵁ W)) ↔ s ∈ N.obj (op W) := by
  rw [mem_push_iff]
  exact mem_iff_of_eq (M := M.restrict V.ι) N (pre_image_eq V W)
    (le_of_eq (pre_image_eq V W)) s

/-- The map from `N` to the restriction of `push V N`, on presheaves of abelian groups. -/
noncomputable def pushAb (V : X.Opens) (N : SheafOfModules.Submodule (M.restrict V.ι)) :
    (mod N).presheaf ⟶ ((mod (push V N)).restrict V.ι).val.presheaf where
  app W := AddCommGrpCat.ofHom
    { toFun := fun x ↦
        (⟨(x : ↥(N.obj W)).1, (mem_push_iff_image V N W.unop _).mpr (x : ↥(N.obj W)).2⟩ :
          ↥((push V N).obj (op (V.ι ''ᵁ W.unop))))
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl }
  naturality := by
    intro W W' f
    ext x
    exact Subtype.ext rfl

/-- The map from `N` to the restriction of `push V N` to `V`. -/
noncomputable def pushRestrictHom (V : X.Opens)
    (N : SheafOfModules.Submodule (M.restrict V.ι)) :
    mod N ⟶ (mod (push V N)).restrict V.ι :=
  (SheafOfModules.fullyFaithfulForget _).preimage
    (PresheafOfModules.homMk (pushAb V N) fun _ _ _ ↦ Subtype.ext rfl)

/-- The map from `N` to the restriction of `push V N` preserves the underlying section of `M`. -/
lemma pushRestrictHom_app_val (V : X.Opens) (N : SheafOfModules.Submodule (M.restrict V.ι))
    (W : V.toScheme.Opens) (x : Γ(mod N, W)) :
    ((pushRestrictHom V N).app W x : ↥((push V N).obj (op (V.ι ''ᵁ W)))).1 =
      (x : ↥(N.obj (op W))).1 := by
  have hv : (SheafOfModules.forget V.toScheme.ringCatSheaf).map (pushRestrictHom V N) =
      PresheafOfModules.homMk (pushAb V N) (fun _ _ _ ↦ Subtype.ext rfl) :=
    (SheafOfModules.fullyFaithfulForget _).map_preimage _
  change (((SheafOfModules.forget V.toScheme.ringCatSheaf).map
    (pushRestrictHom V N)).app (op W) x : ↥((push V N).obj (op (V.ι ''ᵁ W)))).1 = _
  exact congrArg (fun φ ↦ (φ.app (op W) x : ↥((push V N).obj (op (V.ι ''ᵁ W)))).1) hv

/-- The map from `N` to the restriction of `push V N` to `V` is an isomorphism. -/
instance isIso_pushRestrictHom (V : X.Opens)
    (N : SheafOfModules.Submodule (M.restrict V.ι)) : IsIso (pushRestrictHom V N) := by
  refine isIso_of_bijective_app _ fun W ↦ ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · have h := congrArg (fun z ↦ (z : ↥((push V N).obj (op (V.ι ''ᵁ W)))).1) hxy
    simp only [pushRestrictHom_app_val] at h
    exact Subtype.ext h
  · refine ⟨(⟨(y : ↥((push V N).obj (op (V.ι ''ᵁ W)))).1,
      (mem_push_iff_image V N W _).mp (y : ↥((push V N).obj (op (V.ι ''ᵁ W)))).2⟩ :
        ↥(N.obj (op W))), ?_⟩
    exact Subtype.ext (pushRestrictHom_app_val V N W _)

/-- The restriction of `push V N` to `V` is `N`. -/
noncomputable def pushRestrictIso (V : X.Opens)
    (N : SheafOfModules.Submodule (M.restrict V.ι)) :
    mod N ≅ (mod (push V N)).restrict V.ι := asIso (pushRestrictHom V N)

/-! ### Comparison with a submodule -/

/-- If `B` is contained in `N` over the opens of `V` that lie in `W`, then `B` is contained in `push
V N` over the opens of `W`. -/
theorem le_push_of_le_image (B : SheafOfModules.Submodule M) {V W : X.Opens}
    (N : SheafOfModules.Submodule (M.restrict V.ι))
    (hagree : ∀ (W' : V.toScheme.Opens), V.ι ''ᵁ W' ≤ W → ∀ s : Γ(M, V.ι ''ᵁ W'),
      s ∈ B.obj (op (V.ι ''ᵁ W')) → s ∈ N.obj (op W'))
    (T : X.Opens) (hT : T ≤ W) : B.obj (op T) ≤ (push V N).obj (op T) := by
  intro s hs
  refine (mem_push_iff V N s).mpr ?_
  exact hagree (pre V T) ((image_pre_le V T).trans hT) _ (mem_of_le B _ hs)

/-- If `N` is contained in `B` over the opens of `V`, then so is `push V N`. -/
theorem push_le_of_le_image (B : SheafOfModules.Submodule M) {V : X.Opens}
    (N : SheafOfModules.Submodule (M.restrict V.ι))
    (hNB : ∀ (W' : V.toScheme.Opens) (s : Γ(M, V.ι ''ᵁ W')),
      s ∈ N.obj (op W') → s ∈ B.obj (op (V.ι ''ᵁ W')))
    (T : X.Opens) (hT : T ≤ V) : (push V N).obj (op T) ≤ B.obj (op T) := by
  intro s hs
  have h1 : res M (image_pre_le V T) s ∈ B.obj (op (V.ι ''ᵁ pre V T)) :=
    hNB (pre V T) _ ((mem_push_iff V N s).mp hs)
  exact (mem_iff_of_eq B (image_pre_eq V hT) (image_pre_le V T) s).mp h1

end DCAG.AlgebraicGeometry.Subsheaf
