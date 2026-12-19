module

public import BCHM.Session2.AxisTransfer
public import BCHM.Session2.WallSideSource
import BCHM.Session2.CutBounds
import BCHM.Session2.Residues
import BCHM.Session2.Sections

/-! One family of rational germs which generates on both the first target
and the cut. A germ is allowed to restrict to zero on the cut. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Axis
open WallChart
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {S : Side C D.S} {G : Cut C} {n : ℕ}

structure Source (S : Side C D.S) (G : Cut C) (n : ℕ) where
  r : ℕ
  f : Fin r → X.F
  c : Fin r → S.U.F
  s : Fin r → G.G.F
  reg : ∀ i, Reg C.x (f i)
  side : ∀ i, RestrictsFunction S.ν.ι (f i) (c i)
  cut : ∀ i, G.reduces (f i) (s i)
  first : Spans S.H n (fun i => S.field (c i))
  second : Spans G.H n s

theorem source (A : Cuts.Witness S G G.H) (h : SourceWeight G S n) :
    Nonempty (Source S G n) := by
  obtain ⟨_,_,r,a,ha,hgen,hl⟩ := h
  have h (i : Fin r) : ∃ f : X.F, ∃ c : S.U.F, ∃ s : G.G.F,
      Reg C.x f ∧ RestrictsFunction S.ν.ι f c ∧ S.field c = a i ∧ G.reduces f s ∧
        RestrictsFunction A.ν.ι (a i) s := by
    obtain ⟨e,l,b,g,_,_,hb,hb',hg',he'⟩ := hl _ A.unit 1 one_pos i
    obtain ⟨N,hN⟩ := A.valid.2.2.2.2.2.2.2
    have hb'' : b ∈ Sections (e • S.H) := by simpa [Side.weight] using (hN _ _).1 hb
    have hb₀ : GeneratesAt S.H e b (A.ν.ι (genericPoint G.G.S)) := A.ν.generic.symm ▸ hb'
    obtain ⟨t,ht,ht'⟩ := A.leading hb'' hb₀
    obtain ⟨f,hf,hg⟩ := representsImage hg'
    obtain ⟨u,hu,hb⟩ := representsImage hb
    have hr := hb.reduce A ht
    have hre : Represents S (a i) (f/u^l) := he'.symm ▸ hg.div hb hr ht'.1 hb'.1 l
    obtain ⟨⟨z,hz⟩,c,hc,he⟩ := hre
    obtain ⟨c',hc',hs⟩ := A.compatible _ _ ⟨z,hz,rfl⟩
    rw [← restrictUnique hc hc',he] at hs
    exact ⟨_,_,_,⟨z,hz⟩,hc,he,⟨z,hz,rfl⟩,hs⟩
  choose f c s hr hres he hc hs using h
  have hgen' : Spans S.H n a :=
    ⟨fun i => sectionOn.mpr fun x _ => ha i x,hgen⟩
  refine ⟨⟨r,f,c,s,hr,hres,hc,by simp only [he]; exact hgen',
    hgen'.restrict S.normal _ A.restriction _ hs ?_⟩⟩
  intro i y hi
  obtain ⟨t,ht,ht'⟩ := A.leading (ha i) hi
  rw [restrictUnique (hs i) ht]
  exact ht'.1

end BCHM.Comparison.Axis
end
