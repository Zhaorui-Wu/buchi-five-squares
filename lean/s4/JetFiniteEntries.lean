import JetDiffHeight
import JetDiffInput
import JetDiffApply
import JetSeparable
import EntryMain

open Buchi.S4.Window.NF.RR Buchi.S4.Window.NF.RR.JD
namespace Buchi.S4

/-- Uniform logarithmic height control of the finite jet of any formal
branch used in the window construction. The bound holds over any number
field, including at infinity and at ramified points. -/
theorem finiteEntries : FiniteEntries := by
  intro E _ K _ _ _ n p b hn hB hd hδ he he' hk _ h l hl hP k ht
  obtain ⟨u,hu,hv⟩ := equation_BiBound p b hB hd he
  exact coeff_height hn hB (equation_monic p b) (equation_box p b hB hd he')
    (equation_degree p b) (equation_separable p b hn hd hδ he)
    (equation_at h) hl ⟨u,hu.mono hP,hv⟩ (ht.trans hk)

#print axioms finiteEntries
end Buchi.S4
