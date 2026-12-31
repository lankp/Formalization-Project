/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/StalkBasisSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.StalkBasis
public import SchemeTheory.Divisors.AssociatedPoints

/-!
# Sections that are a basis of every stalk

Let `e` be a section of a module `L` over an open `W` whose germ is a basis of `L_y` over `𝒪_{X, y}`
for all `y ∈ W`.  Then `e` is a basis of the sections over every open in `W`.

## Main results

* `DCAG.Divisors.bijective_smul_of_isStalkBasis`; the converse is
  `DCAG.Divisors.isStalkBasis_germ_of_bijective_smul`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}} (L : X.Modules)

/-- Restriction of `c • e|_U` from `U` to `V`. -/
private theorem map_smul_map {U V W : X.Opens} (i : V ⟶ U) (hUW : U ≤ W) (c : Γ(X, U))
    (e : Γ(L, W)) : L.presheaf.map i.op (c • L.presheaf.map (homOfLE hUW).op e) =
      X.presheaf.map i.op c • L.presheaf.map (homOfLE ((leOfHom i).trans hUW)).op e := by
  rw [Scheme.Modules.map_smul]
  exact congr(_ • ($((L.presheaf.map_comp (homOfLE hUW).op i.op).symm)).hom e)

variable {L} in
/-- If the germs of `e` are bases of the stalks at the points of `W`, then a function on `V ≤ W` is
determined by its multiple of `e`. -/
private theorem smul_injective_of_isStalkBasis {W V : X.Opens} (hV : V ≤ W) {e : Γ(L, W)}
    (h : ∀ (y : X) (hy : y ∈ W), IsStalkBasis L y (L.presheaf.germ W y hy e)) {c c' : Γ(X, V)}
    (hc : c • L.presheaf.map (homOfLE hV).op e = c' • L.presheaf.map (homOfLE hV).op e) :
    c = c' := by
  refine TopCat.Presheaf.section_ext X.sheaf V c c' fun y hy ↦ (h y (hV hy)).injective ?_
  have h1 := congrArg (L.presheaf.germ V y hy) hc
  rwa [Scheme.Modules.germ_smul L hy, Scheme.Modules.germ_smul L hy,
    L.presheaf.germ_res_apply (homOfLE hV) y hy e] at h1

variable {L} in
/-- If the germs of `e` are bases of the stalks at the points of `W`, then every section over
`V ≤ W` is a multiple of `e` near every point of `V`. -/
private theorem exists_smul_eq_map_of_isStalkBasis {W V : X.Opens} (hV : V ≤ W) {e : Γ(L, W)}
    (h : ∀ (y : X) (hy : y ∈ W), IsStalkBasis L y (L.presheaf.germ W y hy e)) (s : Γ(L, V))
    (y : X) (hy : y ∈ V) : ∃ (U : X.Opens) (_ : y ∈ U) (hUV : U ≤ V) (c : Γ(X, U)),
      c • L.presheaf.map (homOfLE (hUV.trans hV)).op e = L.presheaf.map (homOfLE hUV).op s := by
  obtain ⟨r, hr⟩ := (h y (hV hy)).surjective (L.presheaf.germ V y hy s)
  obtain ⟨U₀, hyU₀, c₀, rfl⟩ := X.presheaf.exists_germ_eq r
  have hyU₁ : y ∈ U₀ ⊓ V := ⟨hyU₀, hy⟩
  have hU₁V : U₀ ⊓ V ≤ V := inf_le_right
  have hgs : L.presheaf.germ (U₀ ⊓ V) y hyU₁
      (X.presheaf.map (homOfLE (inf_le_left : U₀ ⊓ V ≤ U₀)).op c₀ •
        L.presheaf.map (homOfLE (hU₁V.trans hV)).op e) =
      L.presheaf.germ (U₀ ⊓ V) y hyU₁ (L.presheaf.map (homOfLE hU₁V).op s) := by
    rw [Scheme.Modules.germ_smul L hyU₁, L.presheaf.germ_res_apply, L.presheaf.germ_res_apply,
      X.presheaf.germ_res_apply]
    exact hr
  obtain ⟨U, hyU, i₁, i₂, hU⟩ := L.presheaf.germ_eq y hyU₁ hyU₁ _ _ hgs
  rw [map_smul_map, Subsingleton.elim i₂ i₁] at hU
  exact ⟨U, hyU, (leOfHom i₁).trans hU₁V, _,
    hU.trans congr(($((L.presheaf.map_comp (homOfLE hU₁V).op i₁.op).symm)).hom s)⟩

/-- If the germ of `e : Γ(L, W)` at every point of `W` is a basis of the stalk of `L`, then for
every open `V ≤ W` multiplication with the restriction of `e` is a bijection `Γ(X, V) → Γ(L, V)`. -/
theorem bijective_smul_of_isStalkBasis {W : X.Opens} (e : Γ(L, W))
    (h : ∀ (y : X) (hy : y ∈ W), IsStalkBasis L y (L.presheaf.germ W y hy e)) {V : X.Opens}
    (hV : V ≤ W) :
    Function.Bijective fun c : Γ(X, V) ↦ c • L.presheaf.map (homOfLE hV).op e := by
  refine ⟨fun c c' hc ↦ smul_injective_of_isStalkBasis hV h hc, fun s ↦ ?_⟩
  choose U hyU hUV c hc using fun y : V ↦
    exists_smul_eq_map_of_isStalkBasis hV h s y.1 y.2
  have hcompat : TopCat.Presheaf.IsCompatible X.sheaf.1 U c := by
    intro i j
    refine smul_injective_of_isStalkBasis ((inf_le_left.trans (hUV i)).trans hV) h ?_
    have hi := congrArg (L.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op) (hc i)
    have hj := congrArg (L.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op) (hc j)
    rw [map_smul_map, ← ConcreteCategory.comp_apply, ← Functor.map_comp] at hi hj
    exact hi.trans hj.symm
  obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf U V (fun i ↦ homOfLE (hUV i))
    (fun y hy ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨⟨y, hy⟩, hyU ⟨y, hy⟩⟩) c hcompat
  refine ⟨(show Γ(X, V) from g), TopCat.Presheaf.section_ext ⟨L.presheaf, L.isSheaf⟩ V _ s
    fun y hy ↦ ?_⟩
  have hy' := hyU ⟨y, hy⟩
  have e1 := congrArg (L.presheaf.germ (U ⟨y, hy⟩) y hy') (hc ⟨y, hy⟩)
  rw [L.presheaf.germ_res_apply, Scheme.Modules.germ_smul L hy', L.presheaf.germ_res_apply,
    ← hg ⟨y, hy⟩] at e1
  have e2 : X.presheaf.germ (U ⟨y, hy⟩) y hy' (X.sheaf.obj.map (homOfLE (hUV ⟨y, hy⟩)).op g) =
      X.presheaf.germ V y hy g := X.presheaf.germ_res_apply _ y hy' g
  rw [e2] at e1
  change L.presheaf.germ V y hy ((show Γ(X, V) from g) • L.presheaf.map (homOfLE hV).op e) = _
  rw [Scheme.Modules.germ_smul L hy, L.presheaf.germ_res_apply]
  exact e1

end DCAG.Divisors
