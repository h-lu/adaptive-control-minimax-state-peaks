module

public import PeakReview.Proofs.MixM2.Part0035

/-! Mixed root 2, leaves 633852 through 651181 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlrllrrllrr : start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6bc8f3878738e39878ec3ce0db4d6c36a1ce380f98d7380ec5bdb0f037a37601d9c37c63d8f007ccf1c0f439b26d1e339c3ad1d684f31e86e1d63ad0876366939b88dce1c78ce70eb471807d3cc1e0ef46ec0f4f300e671e783e839d1b1ce381b398fb0de607a7606d9373239d1366d46e200d9b3b36366c0e76c0db3636730d66cc6cd80de71b06cecd8d9b01dce39c1b363674d006f23b871ce38d873b0ee0db4d6c35ac1ce380763f183375a363ab661b3630f1ac79c36c6c6837a1d9a3706e3d86b00f16f9b0ec0de8f601d9c37c637686ec01f33c703f183c6e26d1e38e70e9d198f31ec1ce1d63ad0c1da366c4f1b88d9b31e38e9c3a7619800
  decide +kernel

theorem part_llrlrlrllrrllr : start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.r.l.l.r (by decide +kernel) part_llrlrlrllrrllrl part_llrlrlrllrrllrr

theorem part_llrlrlrllrrll : start.l.l.r.l.r.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.r.l.l (by decide +kernel) part_llrlrlrllrrlll part_llrlrlrllrrllr

theorem part_llrlrlrllrrlrl : start.l.l.r.l.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1f0be5b381c3cd61dc1d69ad86d43c879d1b5a0f3583e25b33a6a369ab5439ac6b600
  decide +kernel

theorem part_llrlrlrllrrlrrl : start.l.l.r.l.r.l.r.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1dc4ba786e1e63b81dc43ce1e707666b46cd8d9a07c8ed6a072f5870d9b1b346cd8e5c9b039c78e4d87a3c38e6e8735a3878e41aad5a683674733cb0766396ce0e078bcdd070f38787a6d86b6366c0f3740379c3e06cd8d726c3c66c6e8cdad135c80f3879c1b666b46cd8d9a03e9e607ac1bd9c1e7a01d8dd1398e6d866b5a272d90e735b06d8d6c387637446b6366c368d658e9b61c6b5a2073d0f4d6c0f4783a761ad8d9b306ce6399b3836a8737439ad1c0f63cc1ccd9b31ccd9b01cf43c74d6c073399b361ce360e71b361ce366c1ad336983a7986b6366cc1b398e66ce0d6ac0365a6a6ab51ad366c2e5365a36596a81af58636731b347336396c9b039c78e4d87a3c38e6e1cd68e1e3906ace569aa00
  decide +kernel

theorem part_llrlrlrllrrlrrr : start.l.l.r.l.r.l.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x79b8e3b1dc1b80ebe20f17ae60f06bc3ba1d9b1b3366c07635b1e81b3b3983b38d8d9b1b3603ba1d9b1b3366c0079b8e3ac7706e00
  decide +kernel

theorem part_llrlrlrllrrlrr : start.l.l.r.l.r.l.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.r.l.r.r (by decide +kernel) part_llrlrlrllrrlrrl part_llrlrlrllrrlrrr

theorem part_llrlrlrllrrlr : start.l.l.r.l.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.r.l.r (by decide +kernel) part_llrlrlrllrrlrl part_llrlrlrllrrlrr

theorem part_llrlrlrllrrl : start.l.l.r.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.r.l (by decide +kernel) part_llrlrlrllrrll part_llrlrlrllrrlr

theorem part_llrlrlrllrrrll : start.l.l.r.l.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x7ba135d6c72d83e80ef41c6bc5c9d6c3a6b9607307363363d169b0f1cda26e31e6396ce0cda4d680
  decide +kernel

theorem part_llrlrlrllrrrlrll : start.l.l.r.l.r.l.r.l.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x7a3669acd839c6cd1ce369b070d67331b4e5ac239738f4638738fa1d8ecc361e3d181b35359ab41ad3656a395a6e8b36509e4f3836a359ac6b4d5a10f89e706cd35a3726c72cd06ce39b49b43c6e8e1b1e8e356cc4e6c8356b341e3669acd839c6cc738da6c1c1f0e3c763b30766c3b4d83707d0ec7661b03c78da1f06ecd86b66c0d7364da1b39ac73641d3a0f1d8ecc1d9b0ed360e74035a72b51ab4d9672836c59cb1d4eb22d374586b4d9b0b936c58ead276546729d4eb48b5070e5e3638738e71d3b30d86f01acd635a6ad06b4d95a8d669ba8b3650c0
  decide +kernel

theorem part_llrlrlrllrrrlrlrl : start.l.l.r.l.r.l.r.l.l.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x7dc18df63b03e03723d9eb6360f66c0ee671b07ad36007f5b03c397b360f6007bb70dccd81dec1b7007a7cce98766c073ba6730f33980079b9c76380ebd03b76e1cc3ec378039bb1d9803b8d6a1f07ce87361e383e70d9cc3ce873603ce8e74364b66c9a87b1c76386c99ce8e74364836ccd1ad9b196cc1ae43b1e7187669b0ece4d36681d63ad0da06e71b2d983e36a0edb0f386ce607d86db01e5c9b267638ec70d930f399cc6c981b3665ce32366d990e9d6187ba1cd8783e70e730ee86d80f3a374392d9c9a1ec71d8e1b899ba3743920db3346b9c65a86ba401f2f1c0f0ff0e1cbcd87c01fc40ec5f2797380f0733d1d3b06c9e343c6763ccc3ab1d95a83a9d5a1d0f474ec1b200
  decide +kernel

theorem part_llrlrlrllrrrlrlrr : start.l.l.r.l.r.l.r.l.l.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x72f30bf1c78f01d61f2f61f03976b3660f600fc5e3c01d8be4f4ec0d8399d3b0ec7583744ee8721d8e3cc7c67075a3ce32d0763ab0e874ec3b1d60dd101e2f137387935cb00
  decide +kernel

theorem part_llrlrlrllrrrlrlr : start.l.l.r.l.r.l.r.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.r.r.l.r.l.r (by decide +kernel) part_llrlrlrllrrrlrlrl part_llrlrlrllrrrlrlrr

theorem part_llrlrlrllrrrlrl : start.l.l.r.l.r.l.r.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.r.r.l.r.l (by decide +kernel) part_llrlrlrllrrrlrll part_llrlrlrllrrrlrlr

theorem part_llrlrlrllrrrlrr : start.l.l.r.l.r.l.r.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x73d0bee84738f1c9cc39c7a70b9c5b207b1adc03798e5ce07d07d8e1f036f1bb03d380fb1c3e07ec7a07b1c06e333746726d0d9b8c763cc38d94f466c80fe847339c9b0e71e9c2dc67200
  decide +kernel

theorem part_llrlrlrllrrrlr : start.l.l.r.l.r.l.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.r.r.l.r (by decide +kernel) part_llrlrlrllrrrlrl part_llrlrlrllrrrlrr

theorem part_llrlrlrllrrrl : start.l.l.r.l.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.r.r.l (by decide +kernel) part_llrlrlrllrrrll part_llrlrlrllrrrlr

theorem part_llrlrlrllrrrr : start.l.l.r.l.r.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1f42f9c6ce07d03c79c1d6c6cd86ad683b887a761ab6683c3e25b33a78a36a78ae590d66cc6b600e5ce1dc2f8c0
  decide +kernel

theorem part_llrlrlrllrrr : start.l.l.r.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.r.r (by decide +kernel) part_llrlrlrllrrrl part_llrlrlrllrrrr

theorem part_llrlrlrllrr : start.l.l.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlrlrllrrl part_llrlrlrllrrr

theorem part_llrlrlrllr : start.l.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r (by decide +kernel) part_llrlrlrllrl part_llrlrlrllrr

theorem part_llrlrlrll : start.l.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l (by decide +kernel) part_llrlrlrlll part_llrlrlrllr

theorem part_llrlrlrlrll : start.l.l.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b5692ba5335ad25729a9ab52d355ad3516356a169aadaa56a6a2c72b50
  decide +kernel

theorem part_llrlrlrlrlrlllll : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6d54
  decide +kernel

theorem part_llrlrlrlrlrllllrll : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x7aad515ea297559aad50cb0cd36ab54bd515aa464
  decide +kernel

theorem part_llrlrlrlrlrllllrlrl : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x75a6b479c2f384ece17621ad3a5d279c2f3840eb4b43b35354d9ab5070eb4f319e623cb45e89cce8cd0d69ad1da782ec4d6b45e881b5a5ad30756a5ab5230f6669b36361336b498d5aa3b3636366cc275a91d699b363131ea4b543a874735d496ca99b65b24cd5d24d544c3b3a5d23b07561d9ca743b075a6b47c70bce13b385d621ad3a5d279c2f3840eb633a43acd4d5359cad41c1ed8ec27591d9b1a9b35a13ab521d96933d2476c7613ac8eb2d69186b4b50eab523d99a6cd8d84cdad268d56a8ecd8d8d9b309d5a91d699b363131ea4b543aa1e90356a99d933c930d5a5cad4c4
  decide +kernel

theorem part_llrlrlrlrlrllllrlrr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d9ad1d83b0ecd4e8743ce3ac98f30d58ed8ec2d99b3611d974875a5d2276c7613ac8eb2d69186ad41d596ad483d1c79c759316ac3aa83669a67330e569ad18
  decide +kernel

theorem part_llrlrlrlrlrllllrlr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.r.l.r (by decide +kernel) part_llrlrlrlrlrllllrlrl part_llrlrlrlrlrllllrlrr

theorem part_llrlrlrlrlrllllrl : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.r.l (by decide +kernel) part_llrlrlrlrlrllllrll part_llrlrlrlrlrllllrlr

theorem part_llrlrlrlrlrllllrrl : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d56a5cad522b675514
  decide +kernel

theorem part_llrlrlrlrlrllllrrrl : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x79b361b6c13cb688ecda366b42756c90db4da2b5a50ed8ec276c7611dad86e704f2da21d9cc5d26d368a0e66ab5a435a5d2d313b36366c2746d6c4c6b4e951d9b1b3984ead923b36270e9ad2ba506c9b548e9672acb655ca9266e2ea48eb4ec5d88eb45e89b3a2d0d69ad1e9e0bb13ad17a2075a5ad21d5a96ad48c733ce19d89d8cf11ce2ad951d8bb13ce19d88e6745a738a839d1aad690f5511cdd496ca96d96c9335749355133a6672acb655ca9260d56ab48da4
  decide +kernel

theorem part_llrlrlrlrlrllllrrrr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x77323b990ee362dc6c4dc6e16cd8839c79c5b8d89ce2d9b103ac3b51c754738eae4863e389f1c476c7613b63b08799cc5ad26ce62e907993cc8f389f1c43ba3782d9b1399cc5ae481d69748764ce933b26764c630f6669b36361336b498d68ecd8d89e475a66cd8c4c7a4b4319cdd496ca96d96c9337493544c3b35a3b0761d69ad1e62f384ec5d886b4d7989af3103ccb50766a743a3b4d354d9ad2187b4e8b666b44765c875a4bd2476c64ec8eb35a261aad43ab48f6669b36361336b498d5a8ecd8d8d9ad09e475a66cd8c4c7a92d43a1d0356a5ab5350e556b4a4
  decide +kernel

theorem part_llrlrlrlrlrllllrrr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.r.r.r (by decide +kernel) part_llrlrlrlrlrllllrrrl part_llrlrlrlrlrllllrrrr

theorem part_llrlrlrlrlrllllrr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.r.r (by decide +kernel) part_llrlrlrlrlrllllrrl part_llrlrlrlrlrllllrrr

theorem part_llrlrlrlrlrllllr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.r (by decide +kernel) part_llrlrlrlrlrllllrl part_llrlrlrlrlrllllrr

theorem part_llrlrlrlrlrllll : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l (by decide +kernel) part_llrlrlrlrlrlllll part_llrlrlrlrlrllllr

theorem part_llrlrlrlrlrlllrl : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x73398e36399b319b398c6c9ab2c3ac99b569350d7471ccce638d8766836a8d5a96b5313669b46cd46cce668d4726ad58a6cd358da6c6ad234da51acea2d4d5b19687336638e6731c364d66b16399a6d1ac9b34e668d61b26ad69a28d6719ab35689ad1ad071ad5a48d6ad5a45a6cad36568e8a3d1c6bab0e1d9b07ac38ed81ad87334cec6627338e63d0d8e66cd1d873398ec1b26b4d68b0d5a719c9ad0e5d96871ccec3783d4361d9a0d68d5aa67335311d6a5ad48cd35ab2d5a919a0
  decide +kernel

theorem part_llrlrlrlrlrlllrrlll : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x7cc7c761f078ec3c7600fe178e8e703e2793b1d8d83c766c0d9c6ad4738d9a803f8f0e07bb0ce71c78e3c7003e66c366c63671b34d8db1b06b4d8d0e5ad1ad26d8d8e8d690db331e71cc366c687635a4d99ab46b480dbcae71a0f646cf20f946ead9036a6c36729d1ab4b534d35a5a9d2d46c1b239db47073b21b3363666a1bd8e3439db1c0d9d1b33606ccd94d99aa1d8cd3b19a356a3b19a72b50d96b23a4399b31ab51cd98d5a86b4729b335365a35a3666a6ccd472b43a3439ea19b361d5a6b4b51ac74d5a35a0c73ca79c6837646b3a0f9473a9d9036a6c3a669ca794752e534d35a5b29d2d46c1b21ba39aa3c6c35a3664d666ccd46cad46cd66356ca1ad1ca06b55ca96ad9520
  decide +kernel

theorem part_llrlrlrlrlrlllrrllr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1fc82ed96c3a6ad690f1d40f93d39a39c18f85b361da6b2d46b1d368d6830f16b475689e39a3c70d68d90f27a74d1ce831bad18f16b4756c881d69a99b34d63580
  decide +kernel

theorem part_llrlrlrlrlrlllrrll : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.l.l (by decide +kernel) part_llrlrlrlrlrlllrrlll part_llrlrlrlrlrlllrrllr

theorem part_llrlrlrlrlrlllrrlrlll : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x79c5c8cec63b1738b9c46b535a89d3a36343a5b1a9b8b92e93996e250ec9e9647717268eb62e921e5a69ad2738b7133a40
  decide +kernel

theorem part_llrlrlrlrlrlllrrlrllrl : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1f3ca3c1e6683cf0f81e6e646d9c4db8dc21cf29b67103cd8dc39c6c03e71879e56e8f087ad23c99d5b241f28dd5ad206cd8d9a366cd807c7587c0f636c369b43b1b680f4cee36366c23b3866d9733443b4d8672b475a336c71439dcc7847933b8d8d9b087933ab648ecd8672b40d9b1ad1b3635a00
  decide +kernel

theorem part_llrlrlrlrlrlllrrlrllrr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1e78783cdcc8db389b71b8439b95b3881e71b1b8c0de1e1e370f3839e701adce26d9c61ab746f04d973398c1b9937388db8dc26add1bc103a5cd8dc39c6c03e3ac3e07c6d86cda1cdb01e59dc6c73611b8dc336cb99a21ce398cd8e67319b38a1bba3c2396771b1b3610e59d5a473398ce5606cd635a366c6b407c7586d98db3078eb1b6603b636c369b436c6d86d3680f49cec39d83395ab648e71ce19b2c3674c66b3668a6cd8cd6943761b866d973344738e70ce65ab521d33b18cdb1c5367319acd68a0d66a69b358d600
  decide +kernel

theorem part_llrlrlrlrlrlllrrlrllr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.l.r.l.l.r (by decide +kernel) part_llrlrlrlrlrlllrrlrllrl part_llrlrlrlrlrlllrrlrllrr

theorem part_llrlrlrlrlrlllrrlrll : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.l.r.l.l (by decide +kernel) part_llrlrlrlrlrlllrrlrlll part_llrlrlrlrlrlllrrlrllr

theorem part_llrlrlrlrlrlllrrlrlr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6f9e1e033e2e666c1f1e1f03d87361e38733668d9399b3181f84f8e3c1d9b1c6d8835ce8f30f1e07c7873879c39c0eb4d3669c01bc5e58f33903e711dcce43ce3636c66d8c00
  decide +kernel

theorem part_llrlrlrlrlrlllrrlrl : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.l.r.l (by decide +kernel) part_llrlrlrlrlrlllrrlrll part_llrlrlrlrlrlllrrlrlr

theorem part_llrlrlrlrlrlllrrlrr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1f91f96063e7513ccc1f388f8f50b9b1e0f95b8f086ceb4b5a41e3d641b366366c01f43f85cd8f0073ac6366c3ab64d65ad20e751d5ac80
  decide +kernel

theorem part_llrlrlrlrlrlllrrlr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.l.r (by decide +kernel) part_llrlrlrlrlrlllrrlrl part_llrlrlrlrlrlllrrlrr

theorem part_llrlrlrlrlrlllrrl : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.l (by decide +kernel) part_llrlrlrlrlrlllrrll part_llrlrlrlrlrlllrrlr

theorem part_llrlrlrlrlrlllrrrlll : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ce3670d63b653a871da9b590e1cb435c9c76ca6d43b0e43c6e46e1ce394da1b636c8e6d0d9b1b29ce3941acb536696b21d8ae52ec669d8a6a356c89ce36371d86d30d65ad30d596ad4991ab2d9669a2b65b251d8eb6236c6d90d9b1ac6cd8d943d9c4763ad21d8e366c6a0d65ad26cb50ec669d8cc6ad1e63634e56a1b2d6468db46d86d4da1e36c8de30d9b1b326d06b34d3669a6ac1d8ad4bb199d8a68d5b223671a9cb1ac6cd8d4d99a8d6199acb959a283655b2a6ad590
  decide +kernel

theorem part_llrlrlrlrlrlllrrrllr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x793761bc1f1c731e38f1c03ce1b3b0d9d8366cd8d9b00ddd8dce306eb01d9ad8d8e66c738c1e33a6c6b639c606cd5a3666cad01fce1bc7803f9c03e9ce31cd9835b9c639b300f25e49b3666c9b2e43673363718d96c8366b1b35803e4f9c3b1e0f1e6c01d3761bc1e6731e38e601fc23e8ec74d83c76c0d9c6ad94736366a80d779639ce306f2c07672d8d8e71b1b2c1cce9b1ad8d5a06cd5a399b2b500399d873c1d9a6cd81cb63669ccd846ce8d9d0d9ab6436c6c6c6cb6487b2b50f6650e70e71356c966ca1d9c3ccd8ec6c0ece36366c6c23b3639b07669b36072d8d9a733610f545a6a6cd8ce9356c9680
  decide +kernel

theorem part_llrlrlrlrlrlllrrrll : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.l.l (by decide +kernel) part_llrlrlrlrlrlllrrrlll part_llrlrlrlrlrlllrrrllr

theorem part_llrlrlrlrlrlllrrrlr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7e17c761e1e3ac3c7600fe17368e701fc23f43b1d360f1d8366c6ab651cd8d6a00ff087f0b9cd873803e67079b1cc61ce33ccd8e6c0ece3639b1b08759ab49b34ce907cb5a0f99c1db1b1ce1d03cd6935c6ad9203ece23d1ce83c7a0d9b0ea5cb4d34d96b49cb46c1a39d5b461b3b486cce3666ca1ece239d5b4439c6ccd81b2d94d96a1d8cec6358d5a3b19a6b48d96b234399cccc6cae51ce635a86b46a6e334d998d636666ccd46ad0cc3e16cd876b49b2d691b1d64dad2360c7ad9c43d1ce0f1e836a6c366a746b4d34d96b49ac6c1a1cda39c35a35399b3346ad1ce635a86b46a06b5a56a5ad2b5a520
  decide +kernel

theorem part_llrlrlrlrlrlllrrrl : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.l (by decide +kernel) part_llrlrlrlrlrlllrrrll part_llrlrlrlrlrlllrrrlr

theorem part_llrlrlrlrlrlllrrrrlll : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b362e66c4d973235a66cb584da9d91b1399cc6cc9b32d9b11ad649ab5928d9ad1b3471b2d92729b36359ac2ea4d0ec5ce2dc46b53a274e8d8d1b66c373839c5ce235a69b3356139a9ad686c61d2d8d96c935366b46cd1b1b2d926ca0
  decide +kernel

theorem part_llrlrlrlrlrlllrrrrllrl : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6f0f0f1b8738e7078f380db9c4db388d5ba37826cb99cc43729b9c46dc6c4d5ba3782074b9c6c738e0399e3873c781b8f0e71b8371b86e701d70ec36cd8c6dc6c61b2d9cc6365b36306d9c4db3630d9733989b2d9cc603b361d9b0736398e71b00f9ad83b31b66c0f61b59b3601db1b61b4da1b4db0d9b407a4f1d873b066ad5b24738e70cdc586ce98cd99b45366c66b5286e370cdb2d9a239c7386732d5a90e99cc66ce29b3633666d141ab534d9a6b01ec3c3b66c3ce03d6c1e1db361b66c039c6d8ec369c36c6d86d3a03b1e706cd68dc87398cd94d99b28d6c674a6d28e71ce866e2c738cd946cd8cd6a535b19ca0d5a96ad480
  decide +kernel

theorem part_llrlrlrlrlrlllrrrrllrr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ce3c70e79c0dc78738e706e370e71ce0359f1c46ccdb63b086ce365b3989b2d9b1073cc8d67c710d732e66c4d96ce620766c3b0e71b1ce360367386ce7078e3670f1e1b8d81cdb4db08e79c4399b2d9b18d96b48399b6c7611cdb36886ce365b36346cb5b180db31b66c1b363639c6c0376707876cd86d9b01eb43e703b66c36cd807336c6d986d3a1b636cc369b640763b0d9ad1b4399cc6c6e29b8d8d946cd8d8e94d69473a39d0e6c39c58e6731b1b28d9b1ad1ab64a6b638e941ab52d6a41e3c37383c786db361c0db1b8738d8f31c73039b1ce61b34d99ac1b36365366728e568dc6c6ca6cd8d946b4ad43aa80
  decide +kernel

theorem part_llrlrlrlrlrlllrrrrllr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.r.l.l.r (by decide +kernel) part_llrlrlrlrlrlllrrrrllrl part_llrlrlrlrlrlllrrrrllrr

theorem part_llrlrlrlrlrlllrrrrll : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.r.l.l (by decide +kernel) part_llrlrlrlrlrlllrrrrlll part_llrlrlrlrlrlllrrrrllr
