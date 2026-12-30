module

public import PeakReview.Proofs.MixM4.Part0047

/-! Mixed root 4, leaves 943045 through 962438 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrlrrlrrllrrrllrrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b34d66b0cd936c56c8d5b3471b3689acd5b0e435a6cd1ad4d9cc196ca6ccd9a6b0cb9c51acd3666c6cc39c39b1b3584d6ce196b366c20e760c
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrllrrlrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x74e8
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrllrrlrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b358e761673a2c37166e2c6d6a39ad42d35b26cb5a45a0
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrllrrlrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x72b535a36c5a9b3435b15b629cae51d2b6536c5a8359a734d8d98738366a6b46cb8d5a3666b06b34d63556b4d80db1a6c6e386cd8b94db1b235b31b35a1b606b358d66c3569ab46acd681ad6c70d9b1ad34d980d66cc6cd6c1cdb06b45ab668ad9ad14e95b628733636c6c35a6cd9b0365ce22d99b319b3366989ad98cd9b361186d34e6371c366c66d8d1b36c37035ad26b5a41cadb1395a8d66b46c72b4366c574a6cd62b651d2b66c4db15ca0d996a9b36362e71c4474adb14d69ad4728d65a6b4729ae6359ad03665b3358a74cb5ac51ad2e535a71adb07283671b19b2b9356a1b36c39b0e4db4786b5036c66d8b86b661ab4d6c8d6c3a56d88d7319acd68db01ab4d68d69b0e56a6ad46ad4e5a00
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrllrrlrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrllrrlrlrrl part_llrlrrrlrrlrrllrrrllrrlrlrrr

theorem part_llrlrrrlrrlrrllrrrllrrlrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrrllrrlrlrl part_llrlrrrlrrlrrllrrrllrrlrlrr

theorem part_llrlrrrlrrlrrllrrrllrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrllrrlrll part_llrlrrrlrrlrrllrrrllrrlrlr

theorem part_llrlrrrlrrlrrllrrrllrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1d8b4d5a96ad365686ad4b5b26c4366d31b6c1b36361b4da836c66d8d8725ad8ae536c57286d38da6c6d83712d9a5b626cd8b6c446ccd8d98d6c66ce1b6360dc9ae40e69ab647335a1b66ac39c6e072d35a6ad46ad6a06ad66b43656a359ae1b46b6c0d5a9b2b6946b4d6359ae0d5a0e6666b4d61b63638f1c6c036acd8d64e46cb93631b668ce935a66ac6b360db1b4366b631b6706cd8e1b936861d9b1b361b66c0dab66c360d6c9ada51b54d6a1d698cd9b41cb935a5ab546cad500d66cb1ce2cf26b9161b2cdc58dc6da166b6935b48b40e9d0d69ad1b5a16a6cb58d96ce0ce46cd8db0d9b1b0ce713671b363686c6e36c21ab4ad4d96cc6ccd856a36c71b31b1b3626e3636c366c6c370db46d6841ce18
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrllrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrrllrrlrl part_llrlrrrlrrlrrllrrrllrrlrr

theorem part_llrlrrrlrrlrrllrrrllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrllrrll part_llrlrrrlrrlrrllrrrllrrlr

theorem part_llrlrrrlrrlrrllrrrllrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ccce636c6731b6383669ac6cd8d9b035cc6b359b036a6cd3669ac1dac0da6b5a31ad8cdb06e4d68d9ad6306ccb66c371b19d8c1cb98e8d6b471ad86b6983669b346cd6366b01b68cd36a66da1e8c366c73361b4d8d9b303c9acd3669b300e569ab474dad0ad39d45686e2cdc58b6b51cd5a856a6b5a4d96b48ad40db1ab586d26d8db06b366c366c369b06ad98d8d66cd84d9a6b5a1b623669ac6cd8d9a1ad49b3668d9b601acd5a8e5ab50359acd856d68a6d2b946b662b6b14e57286b34d69b1b4c359b1ab59a0db1b5a0d68b59a6b3636615b34d669ac29ad62b6b4506ce363998d66d8726cd86d68db0e60e6d680
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrllrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad359b0d9b60e6c36b1b587835a69acd1ab535a35a6b41ab59a31b359a35a6b606b363969b1cd30d66c6b34d66836c6d680d69ad1ad356a0cda731b3361d62d4d9ad1a369ac726d8da06e0
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrllrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b358d9b0e5a6ad1ad358359acd1c359a6b358d9a86d8d5b340e669b31b4d98d99b06cd366355b3606b5a70d69acd60369b1b1b46d2d9395a1b366c39b0d6a36b4761ab506cd358da6731b8d83a6d06ad3568d971ad0d95ca72b51cadb1395a8359b34d1b81ae4db168d9b19b4d835b26ad91cd359ad183665a9b8d8cdb183666b1b61acd68d8d5a3699b6381b363668d66b1b3580356a5b2cd9626b358b9c59ce8b10d9b3615a9d8b51ad98cd94d9b1c86cd6369ad0ad4d66b615a8d9a6b4d619b8a6b58cdc506e0
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrllrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrllrrrrl part_llrlrrrlrrlrrllrrrllrrrrr

theorem part_llrlrrrlrrlrrllrrrllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrllrrrl part_llrlrrrlrrlrrllrrrllrrrr

theorem part_llrlrrrlrrlrrllrrrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrllrrl part_llrlrrrlrrlrrllrrrllrrr

theorem part_llrlrrrlrrlrrllrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrrllrl part_llrlrrrlrrlrrllrrrllrr

theorem part_llrlrrrlrrlrrllrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlll part_llrlrrrlrrlrrllrrrllr

theorem part_llrlrrrlrrlrrllrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d636b0
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ab4d5a39e15a738ad0d9ac5ccad4e656a0bb1b5a13569ab46ec2b4dc5686cd8b995a9ccad41736b42366b46cd5a856a6b64dad30ad46ad58e59b2c3566ac6acd9582cdc535699b2e4d86ad4d68dc56ca6c166e286cd8d9b0ae53731b45728d66b46acd9586cd68d69ab4167370a6ad4d68e715ce29ad0d69ad1aad5356a0b3c6d685066ad4d5a8d5a9ab509b35a366ad42b535b26d6915a8d5a6cd86ad3563959ac166ca6ccd9b0d69b1b360b3650d9b1b3615ca6d8d8ae51ab4d5a374569cad0d69ad1cab5355a82cec6d5a853569ad1ab3586b4d68d5a6ad416736b42833569ab51ab5355aa10
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6ad4d5a6ad0d59ab1cad395a0b64d5a9ab3561ab356395a72b416c8dc569b2b46d68d69ad0ad4d6c9b2d915a87636b42b53a6b6456a35a6ad46b5359ac15ca6cb64d96b360ad4175a366b426cad36568dad1ad35a15a9d35b22b50e6d68569d35b22b46b4d68d69b342b5365b26cb6615a82ec6b5a10
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrll part_llrlrrrlrrlrrllrrrlrrlr

theorem part_llrlrrrlrrlrrllrrrlrrrllllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b4d7323936a6cd88da9acd686e8366c5cd6b09b4b35b48e46cb35a39369acd680dc59cb1cb4d687368b36d168d5ab45a6d2d0335b26cd8b46b35a34e9ad887368b6a713973235b89acd68d06b4d68d69ab581396ad68e1e46b35a38d6b62396ad68e06ccd9b0d66c6cd816b62d39a39b6270d6c9ad8b46ad68d39b620dad1ad35a08
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrlllllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b8b6a6b9a136966b691b239969ae64726d35a6b40dac6cd36705ace668d69ad1ad35b026ce62da9acd9a11b362da6b66136966b62da86e20e566ac73742b4e715a1b2b3715a36d1cd6856a6b535b22b50369b16b998c9b2e9472e64d9b1686ad99a36d1b5a0b6669b363987136a7385aba6632369ae616b998d89b8ba641ad35a35a6b40d66b471ad6c472d5ad1c1b362d66b439b45a359b62d1c72d5ad406b4ce5a6c356a6c6cae53606b535b168d6c5a735b10e716d6326b51cb9935b16836b46cd680d8
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrlllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.l.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrllllll part_llrlrrrlrrlrrllrrrlrrrlllllr

theorem part_llrlrrrlrrlrrllrrrlrrrllllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b362d3a6b623a6b35a1e0e5ce26cd8b46b35a8d3a6b620d69ad1ad359a8335a9ad1ad8b4e68732da94d6a35a9ad8b41bb04d6d8b1d1ab5a335b48d6b58c1d935b216b4da3698d69b4b46d2d368388e6ad6871cc6ad6a34e6b6239ab5a1c1ad35a3569b3605b62d368da70d69b62d1b62d36d20e6d68274b4d6d4c6c9d3642da669d2d368dc98710
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrlllll part_llrlrrrlrrlrrllrrrlrrrllllr

theorem part_llrlrrrlrrlrrllrrrlrrrlllrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b369b43666cb4738d9c367380d9b4d9a6cd80b9b85b5399a738e609cb710dab4d6a1d86cd8d9b0d9b1b3605b369b0d99b34738d9c399ce036c6d8d9b1b3602359ccb46b4d687356b41b36366c366c6cd81b4d66d0dd0d9b1b361b36366c0732e635c8d9b135ac6b535b320d59ab51ab356a1b36366b03574cd1b98d61cd5ccb41b36366c366c6cd804d6d89b8b46cd8b935a1ad39b17235b62738b41b6a3366c6c6d8d82e6d86c4da6b35cc86e86cd8d9b0d9b1b3605d359ccd836ac6b358d69ad03c736820
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrlllrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b69b0ec39c738738e7036b4da1d86cd8d9b0d9b1b36036cd89d8738e6399cc1b69b0ec366c6cd86cd8d9b00da74365b1ad91cdb09b63731b11ab668d7326b439ab99681b362d9ad8da1359ad1b62365b1b2d91b3989b4e65cc9ae6406d3a2d9365b2359b3619b366c26ccda43a65cc9b2e646b635a3366c6b6139c66cd35b081ce0d9b385b36c709e4d6c2d9cd8e11b369b136d436d518db1b26d69ad06cd6a6b990db5035a6c6cd86b4da35c9b408
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrlllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrlllrll part_llrlrrrlrrlrrllrrrlrrrlllrlr

theorem part_llrlrrrlrrlrrllrrrlrrrlllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6e6356ad1b3636c0e73740b6c75356cd06e136ad35a8761b38d9c39c6ce05ce9c356cb46ce70d9b0367359ad808daa6cd89b6a1b6a31ccb535cc8d936a6cd88da9ad35a1b6a06b36366c365a6b1ad3604d69cb46b935a1b369c2d69cb41ba335a366c39ad89e1ce2e711ba3366c66d8c08d6c9ad1ad3a5a1cd8b6a6b4e66c135b88e5b89ad06da8cd9b19b4c2e6c6c4da9acd686e1b36370d9b1b816da8cd9b1cd86b637021d2cd723728d726b474b35c835a6b46b4d68736362d69ad00
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrlllrl part_llrlrrrlrrlrrllrrrlrrrlllrr

theorem part_llrlrrrlrrlrrllrrrlrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrllll part_llrlrrrlrrlrrllrrrlrrrlllr

theorem part_llrlrrrlrrlrrllrrrlrrrllrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b359b360e8db18d9b1b361b36366c0da66ccd3730dac1e46cd8d9b1b334dcc0db06e4d69ad1c8d9b19b5359ac0d9ae46cd9b860366cd2d9a466cd56a8da1b363366c6b419ad4b5a935a96b6226cd8b66c4d9b16cd88d366c5b3626cd8b66c46c8d9a5b3626cd2d9b11c9aad9b1355b3623710b56a5b2b9c589ab652d966cd8b110
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrllrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d9cb4c366c6d83ab466cd874e8366c6d1b5b07336c7072d6d31ae41ae638dcc6d9c1ab99a06cd8db1b61b6c0dc8d69ad1b36366c731b67006d2d9939b45ad6388d726cd2dc43726d4b59b11b35b480d6969ab4d5a2e7116cd66b16cd88c6cd66a5b22d9aad5185b4b5a935a5ad489ad3568b66b44e6c5b3622d9ac5b3626cd8b66c468d69ad16b4d7226cd8b66c466b358b59ad1366c5acd688d0b5a96ae526ad4b95b2910
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrllrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.l.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrllrlll part_llrlrrrlrrlrrllrrrlrrrllrllr

theorem part_llrlrrrlrrlrrllrrrlrrrllrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b7235a6b472366c71b4d66b40dc6b711b8d9ba1a0d96738b1b4db0b4d6b1686acd958dad1b169ad8d68b40e70e5b26b646d359ad1a1b4e5b2366d06b4d68d69ab582359ad1b51ad9b11cb66c741cb59ae439b45a359ad1d1ad66b406b4d8d66c396c9b1b62e4d819ad35b168d6c5a7343716d326b51ae4d5ad1a0d69ad1ad35a08
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrllrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b6936c5c6b5b06e236669b9869b98d69ad0366b6c46cd8cdb19b6868366c5cce4c9b4d8b5ccc6472d9397321d8d9a6cd86d82da72d9035d319ad4d68d73306b6a61ad638d6b60d74c39b16b635b320dcc66cb4d68dac06cba5366c5a366c5a6d58d0da9b16ae66326e2da646cb99369b1720366c59b362d16cd8b4d9b16c89b362d366d168b66c5a6cd8b71116d35c89b362d9b135a2d9b16cd89b8b711366c5b3626b916cd8b66c4e71736222db49ad6910
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrllrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrllrlrl part_llrlrrrlrrlrrllrrrlrrrllrlrr

theorem part_llrlrrrlrrlrrllrrrlrrrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrllrll part_llrlrrrlrrlrrllrrrlrrrllrlr

theorem part_llrlrrrlrrlrrllrrrlrrrllrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8cdce1b1b34d96c0d9b1b361acd6c366e035b19b334d9c6d0d6b06cd8d9b0d9cc6cd80d9b19b3635b1ad06cd8d9b0d6c6d1b8d81acce71c6e1b3366c0d9b1b361b638d9c399ce00dc6c39731ac6c9aba668d6c9ad06b998d69b0e6b9981b4d731ae61b348d9c66e19ae6635b1b01b3363a5b30cd9b1ab584d66cb471acd9688d66cd1ce1acd9a26d39b0da435a6b1b1ad3589b2d9365a370d65b26cb5911b363636cd839b60d9b1b1b66c13669ad86d8e6b41b34d6c301ce0
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrllrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6b66c366e70d836d0d9b1c3669b38738d8e706cd8d9b0d9cc6cd86d8db01b36366c36731ab3606cd36730d9a69b36398366b1ad35a035d31ae98366d8db0c6cdb8d81b36361b363366c4d966c6c6acd88d9b1a6c6cd8d26cd8d98db360dc6e4366c6cc6d9b0436c69b70d1ad3636c6c6b4da0d696d8d8c06b4da0
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrllrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrllrrlll part_llrlrrrlrrlrrllrrrlrrrllrrllr

theorem part_llrlrrrlrrlrrllrrrlrrrllrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd9b1a35b361b36c6e0366c6cd8369b16d8e2732d6c6c46cd8d39c6c68d9b1cc6cd8d9b0e41ccb99365cc8d97331b32dc6c603674e86ce60d9b46cd9c71b861b36366c1ad366c59b3628d9b19b3626cb64d8e356a6c435a6ab546cd369a06b5635ac0da66cd8b569ad41b3366c6b61b3606cd8cd6cd88d99b36359ad01ad39c5b23669b46b6368d3671a0d66ad46cd8d9b16cc06ea3706cd8b5a74ce61365b1ad91b4d66b4239731ae706e26b3668d7326b640d6d49b362d66cd846d366c6b61b348365b26b645b4da26cb64d6c8b726b6446d3a35a6d0e5b4e8335a9ab51ad5a84e674e1b2e9c19ab5356c365acd608732b54ec715e328d69ac66b4d626cb64d968cd96b626cb51035b1ad80
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrllrrll part_llrlrrrlrrlrrllrrrlrrrllrrlr

theorem part_llrlrrrlrrlrrllrrrlrrrllrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b98d69b1b635b036d0d5ccb46cd8d9b0d9b1b3607535a6ccd80b9b45a6d359b3360b710d6c66ccb4d73235ccc1b36366c366c6cd816e635a6c6d8d6c0e6d8356d3346cd8d9b0d9b1b3606d4d9a6cd8d9808dac6b4d686daa1b6a31ccb4d723936b1ad35a0da9ccb35a1b6a06b4d8e66c36a5b273391cce4e604
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrllrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x73339c730db31b0da7333665b0399b4e1b3586ce6366c0da9cccdc1b6a1b36366c366c6cd80e6731b86cd86b6365cc6b06cd8d6c35b1b360d96a732d90d9c6cd86b356c06b4dc6d8369acd9c68399b31b3586ce6367300e9c35b1b1c9ae6635a9ad06d4d69b0db581b35cc6c7236666c66b58d69b01ab35b0b9c4d6b19ad88dac66d6273390d66c66cd89b2d35a5a3369ad11b34db0e3669b6135ad1b1ad68818
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrllrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrllrrrll part_llrlrrrlrrlrrllrrrlrrrllrrrlr

theorem part_llrlrrrlrrlrrllrrrlrrrllrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd63366c6acd96c0d9b1b361b36366c0d6c66ccd3730da86cd8d9b0d9b1b360359ac71b362d96a6b641b36366c35a6d1b3606cd8cdce1b1b3365b0366c6cd86b35a366c039c35cc9ad9c46e26ae99a366c46b998d6a6b436b5606ce62dac6cd39c6c139974c6b991cda23671731ad91b89ae6635a9ad9901ad365b22d36b168d6cc5b89cb90d96c9cb645c9b2d4d96c8b91b33639c5b30b9e1356cb45b68818
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrllrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b635b0d9b1366c6ba70d7388359b346cda36635b3607359d3340dc9b358d9b11b336366c36c72e635cc0366c6b61a6ce9c366c26cd8d366c6cd861b36366c366c6d83666c73a36618d9b1b8d86b366c381ad36335b1b44e666cb635b230d9b1ad87638738e70d9ce0e1b363670d9cc6cd86c035cc6b9836c5b4d99b309ada635ac8e6d4472e63639356d3346b9935a06bb2936696d35a66cc2369cb98d6cd83906b4b5a4d96b48b64d696b626d2d9b116e235a6b46b4d686cb66b416da36b426b4d8d98d9b16b4d82dac6b5a10da6c56a6cd9b0d9b0ad946cb64d962d9b1366c5b3626cd8b6466b5a4e5a881b4da0
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrllrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrllrrrrl part_llrlrrrlrrlrrllrrrlrrrllrrrrr

theorem part_llrlrrrlrrlrrllrrrlrrrllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrllrrrl part_llrlrrrlrrlrrllrrrlrrrllrrrr

theorem part_llrlrrrlrrlrrllrrrlrrrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrllrrl part_llrlrrrlrrlrrllrrrlrrrllrrr

theorem part_llrlrrrlrrlrrllrrrlrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrllrl part_llrlrrrlrrlrrllrrrlrrrllrr

theorem part_llrlrrrlrrlrrllrrrlrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrlll part_llrlrrrlrrlrrllrrrlrrrllr

theorem part_llrlrrrlrrlrrllrrrlrrrlrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6ce719a36738cd0
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrlrllrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8b5b31cd8d9b04d9cb1cda23a669ccba61b3989b63665a6b990367316b4d9a366c6d826e362db1b63b046b9935c8d6cc6ccd984d9cc6ce620d66d38d1b16d334d9b16d30d1b532d5b33451b5370b574cd1a3716d341ccce670d96ce1ad9b03a74ccda74730369ad169b358b64359b331b5a39b216ccd366c6cc3646d4e6e0b56ccd190366732d35cc8da86b6a61b358cd9b16ad35a836674cd39974c36a06cb6a5366c5a366c5a9b5366c436b1c5acda668c9b2da94738b6a64e65a6b991a80e659ccb16b35a36359ac709ad35a2da6c66c9b362d911b4dc8732e64d8b59ac6b3587384d69ad16cd8b66c4d96c88d9b640
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrlrllrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ccb59b3469396cc8d9b16cd636c7826b35a366e10d996b3668c9ab6c646d8b59ad1cc4d9b16ce620d9a6cd86b5a6c356c86d8d9a6ce60738ce7185ab668d66c731acd68d9d036ae668366c66cd8c31b36366c35a6b0d6c6cd8d96c0e66738d833669ccc6cda366d0d6cd81b4e99a6d38e981b4da335a6d1b06835ac66cb66c46ccd6c9ad91b606cd8b6395a36b19b362d5a6b501ad632d69b3614e56d628e65b58a6cd8b50d9ac66cd8d96c26cb5a6cd845ad632e669cce9864e65ad98a0365ad35a26cb5ac46cd86ad69ad135ad362366c0
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrlrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.l.l.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrlrllrll part_llrlrrrlrrlrrllrrrlrrrlrllrlr
