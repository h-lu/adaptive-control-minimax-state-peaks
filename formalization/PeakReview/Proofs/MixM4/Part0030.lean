module

public import PeakReview.Proofs.MixM4.Part0029

/-! Mixed root 4, leaves 588229 through 607973 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrllrllrlrrrllrll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b5a2da9c4db46c5b23969726ae58d9b10dac5b349b5a2da9b11b4e5c9720d5ccc5733372274ad5ccc51ab6a4d6a1b371b0dab99835a59b362c356b49ab6a50355ccb46cd89cd5b11b56b0e1b9362e4d5b4b46cd88d5aa6cd89b5aa06ba535a366c5a6d2d0e95ad629ae51ad4d9b1680d96d26cb646cd86ad935a5ad236c0
  decide +kernel

theorem part_llrlrrrllrllrlrrrllrlrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad2d5a935a56ad48d9b0d696ad26b4ad5a91b360
  decide +kernel

theorem part_llrlrrrllrllrlrrrllrlrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b670e62da993699ad8e85b36239969b38b51b36275356d10d6a6cd8d9b05acda668e6c26d6c398b6a711b6639b382e9b13a59ad8b91b3620d5d3319b334d997309d2d5b31174ad6a5366c5a86d334d69d1d30e366c5d31b362d9c44d6d4c66cd3665b08b5a99cccda71a272da910
  decide +kernel

theorem part_llrlrrrllrllrlrrrllrlrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1cccd9c68d69ad1ad35a0b69d1a6cda3661b36c135c9ad35a172cda668dc236a6ccd985ab998e6c26d6c398ba6c436719b31b36366c366c6c1b3636c36c35a6c9ad341d336c70d699b31ad33698369c69b368e61b6366c05cd66a2e6726b344e66d4c5ab998d9b083671a6cd8e61b2da6d0d6c86ba635a71cc6b4d68da606cd8cd9b185cccd9c68e3674731cb6704d7319cccda71a226cd8e36c70d9b0da66b6386d35a3670d96cd80d69ad1b1ad35a360b5a6db0d86d399a6ce3981b363366c610
  decide +kernel

theorem part_llrlrrrllrllrlrrrllrlrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.r (by decide +kernel) part_llrlrrrllrllrlrrrllrlrrl part_llrlrrrllrllrlrrrllrlrrr

theorem part_llrlrrrllrllrlrrrllrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r (by decide +kernel) part_llrlrrrllrllrlrrrllrlrl part_llrlrrrllrllrlrrrllrlrr

theorem part_llrlrrrllrllrlrrrllrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.l.r.l (by decide +kernel) part_llrlrrrllrllrlrrrllrll part_llrlrrrllrllrlrrrllrlr

theorem part_llrlrrrllrllrlrrrllrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b5362d5d33464d9b174a366c5ca74b35c8d9b10d5d3346cdc16d334d69d1d30d89b4d8b574cc6474db0b5a9936d1b17320e99a6b4e8e616b4d36366c5ad309ae98b59acd116b52b59b3345356d4a1b4cd35a74730d9b16b4e1ab5a6b40dc9b334d99730365b22e59b4cd15b4cd35a6d1cc29b92b57334503666d169d36c474d6c4f06cd8b94e5b4c5b3623566ccb51b362735b1072b694d68d69cb436a5acd9689ada45aba94d680d69ad91b1b35a3835c9ad1b362cd696874cb5a98d728d71b362d06d872d6a4d72366b0d6a56ccda5a272b5a91ba4d60c6b4da5a3a5a7435a6cd8b46cd8b4e9683359ad1acd86ba4d68d66b410
  decide +kernel

theorem part_llrlrrrllrllrlrrrllr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.l.r (by decide +kernel) part_llrlrrrllrllrlrrrllrl part_llrlrrrllrllrlrrrllrr

theorem part_llrlrrrllrllrlrrrll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.l (by decide +kernel) part_llrlrrrllrllrlrrrlll part_llrlrrrllrllrlrrrllr

theorem part_llrlrrrllrllrlrrrlrll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ce98ba6cd359b04ec746ec16ce623666cc5b3626ae58da6e610da5ad3b1b1b826cd8ba6ccd9b0472af1399b16cd88359ad1ad86b4d68d9b02e6ccd6616b5366c26ce62db11b362ec4e99b85b3621b36666cc2d5cc6d34d6139b335985b5366d82396d89b362ed106b4d68d66b1ad04e669b985b3626d2d9b11b54d9b137486cd8b6ad9a13996cd88e666d16cd89b5356d106ad35a356b1ab505b362e4d9b168d6d169d35b10dad985d3626cd8b91b362e4d6c5b3620d66c6b535a08
  decide +kernel

theorem part_llrlrrrllrllrlrrrlrlrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrllrllrlrrrlrlrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ccb5d8e135b36235b1d16ce626ce669b98435b26b91ab6d3135b3620e9d1ab4d686ce9d036a6cd366c16ae99a36c26ce62e991b398ba6c4da66da1721b3366c760e99a738ba61b368d9b0367386ad9a39b02e9b34d9b05ae58d9b826ce62e6c41ab535a359ac6b3580
  decide +kernel

theorem part_llrlrrrllrllrlrrrlrlrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x74b5a6c6cd8db04d9b16cd9b1d823731b16b53a746c6ce7026cd8b99d8c435ae49ada46ccb66cce1365ad6c70836a6b51aad355a8738ea7503a66733986cd8d9b0d9b3605ad3a398da6b46ce0d69ad1ab535a09ad8d9ad1b6c0ba666d38d1b4d68d69ad046b535c6c6cd63660b573346b4d68d69ad04e678c5b536736086cd8d98d9ce1b60d9b1b386d9c1b36366c366cd80d9b1b8d86d3a398e9d1ce0d9ad1b35b00b969b363639c16cccd9b18d69b31ad3609b4ec6c6e82d5ccc6b4d68d6a6b4106b3563566ac3569ab46acd580
  decide +kernel

theorem part_llrlrrrllrllrlrrrlrlrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.r.l.r.r (by decide +kernel) part_llrlrrrllrllrlrrrlrlrrl part_llrlrrrllrllrlrrrlrlrrr

theorem part_llrlrrrllrllrlrrrlrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.r.l.r (by decide +kernel) part_llrlrrrllrllrlrrrlrlrl part_llrlrrrllrllrlrrrlrlrr

theorem part_llrlrrrllrllrlrrrlrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.r.l (by decide +kernel) part_llrlrrrllrllrlrrrlrll part_llrlrrrllrllrlrrrlrlr

theorem part_llrlrrrllrllrlrrrlrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6d3730b66c4d72c6cd88d6a9b3626da8367316d7309ad336d0b66c4733368b66c4da9b3620d9b1ad3682d9b1726cd8b46b62d3a6b621b5b0ba6c4d9b172366c5c9ad8b41acda6c136a5b3626e916b693272cda2d9b1396b6233a96cd89e445ad8b4d6b48d6d26366c5a6b62d1ad8b4db48388
  decide +kernel

theorem part_llrlrrrllrllrlrrrlrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1d33b1c2da9acd8d5a9ac136d1bb05b688d9b1cc6d9c16ce989ab6968dc9b10d9b363a17333668e71b361b39c09b362da9b36366c11cce98ba6b34d5a6c13b1b46ec16ce988359b1b361ad35a359ac0b6a6b6366b05aba668d89b362ea646ce62e9c4dc6c5c872cda668d69ad1ab535a0b69c69ad368e98736366c1369acd5a85aba668dc23a6cd359b05ae58d9b09b398b9b106b4d68d5a9ad04dc9b1726d2da6c46d4b69b137521b362e73684d9b16cd88e669b985b3626d2d9b106b4d8d5a9ab4172d4d9b168d9b169d2d6c439b16d4c9b362d46cd8b64d6c5a0d9b3608
  decide +kernel

theorem part_llrlrrrllrllrlrrrlrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.r.r (by decide +kernel) part_llrlrrrllrllrlrrrlrrl part_llrlrrrllrllrlrrrlrrr

theorem part_llrlrrrllrllrlrrrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.r (by decide +kernel) part_llrlrrrllrllrlrrrlrl part_llrlrrrllrllrlrrrlrr

theorem part_llrlrrrllrllrlrrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l (by decide +kernel) part_llrlrrrllrllrlrrrll part_llrlrrrllrllrlrrrlr

theorem part_llrlrrrllrllrlrrrrll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6d38
  decide +kernel

theorem part_llrlrrrllrllrlrrrrlrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1acd58d66ad0d66ad1b3582d9b13566ad1ab4d5a1ab4d5a3569ab416e362366ac6cd61b358d9b05b3626ad395a3569ad0d5a6cad1ace5682e71ce10d5b361b16cd89acd62d5a6cad0d69b16ac8b5c6b446cd8d9c366c6c2d9a9359b2b46cd5a1b3568d9b05ce39c20
  decide +kernel

theorem part_llrlrrrllrllrlrrrrlrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d366c3b1b0eb4ccd8369b65a8b5a6b4d446cd66c7486cdc8d9b06e59b3390d5a6a6ad4d5a86b366c0cdacd1ad344dab4d4d9a19d5a30365a6e36363b1b072cce99b31b360dad0db1d0d9ad46cd9b186cd8d9b00
  decide +kernel

theorem part_llrlrrrllrllrlrrrrlrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6d36a96b35a6a2366cd8e90d9b46cd836cce46ad2d936569ab45b3621ba36972d321cd6a6b46cd84db36a036c6c6d8c5ccce663669b3426cd8b5ac366c5ad88d66b3846b4e8e6365b38366c4e5b531b38ba635b3881b652d66b4d44db1b1b6316ae663669b342366c749ad68e8d96d836c6c41b38d366c74366c2d9b46ce1b36367064e5b531b16d38d35a6d1d30c8d5c9b173336718c9d32d72c50d99c9b34d686cd8d8dc361b638d6c74369b4366d1cc6cd8d9c1c19b4b969935c9b173336718c80e599b4cd98d9b06e5a1b63a1b8da371b3630dc6c6e3606b535a6b9836b50f463999b31b361b935a6b981b5a740d9a5b29ad35c8d46b368d369ad35a06b4d9a5b28d9b19acd8d6900
  decide +kernel

theorem part_llrlrrrllrllrlrrrrlrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrllrllrlrrrrlrrl part_llrlrrrllrllrlrrrrlrrr

theorem part_llrlrrrllrllrlrrrrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.r (by decide +kernel) part_llrlrrrllrllrlrrrrlrl part_llrlrrrllrllrlrrrrlrr

theorem part_llrlrrrllrllrlrrrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrllrllrlrrrrll part_llrlrrrllrllrlrrrrlr

theorem part_llrlrrrllrllrlrrrrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8db0d9b1b0da6cd874e0da6ccdc691b36336672d9c3606cda366b072db2d9135a6cd8d8e705b38cd98d9b1b1b363608da6cb4b9b3364436e346b69b1c866cda0366b516cd89ce3366c46b58b5b135b16b621ab69c4e56d9388cd996b3526b4e2d96a6cb444e7466cd6d3230d9b169b362d16b2cd9b1689ab39968b66cd2d103366c6c6ce1ad35a35a6c366c6b41b3636c36c359ac72c6b358d606d39696e5c88d9b363950d9b46cd835a6ad1acd61b3568d9ad03726d68b66b3511b35c86cdc8d9b06cd6366c366b46cd804
  decide +kernel

theorem part_llrlrrrllrllrlrrrrrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b355b5a2366cd8d0d9b1b360d9b1b361acd6366c0b69d68b66ad11b3721b368d9b06b635b0d6c6b604d9d3173666b309b68dad82d9cc472e4b66c4d5cb1b4d886d68b66ce336613673173666b308d7272e4b66c41ad35a359ac6b4173666b30b5a9b361367317362366c5d89b362d0e6b35172e4d66a27359ac2d6a6cd8472e4d9b17620d69ad1ab535a08
  decide +kernel

theorem part_llrlrrrllrllrlrrrrrrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrllrllrlrrrrrrrrll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x74cd3674730d9b1b361b36366c0b5a74731b35a36706b4d68d69ad04d74c6ccd635a66cc174ccd69d1a366c6cd8235a9acd8d69b05ab99a366c6cd68273398b6a6cd843671c6cd8e1b35a366c366c6cd81b363670db360d6c6cd86cd8d9b01b4cd6c70d69ad1b361ad35a369b40d69d1cc6d368d9c1ad35a356a6b405ad366c6c6cd82e666cc6b4d366684dc9acd8d9c6d05ab998d9ad1ad35a08366b1acd61acd6359ac0
  decide +kernel

theorem part_llrlrrrllrllrlrrrrrrrrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ab6639c6cd8738e702e999b3a3986cd8d9b0d69ad1b3604f1c6cf05ab998d9b1b386b4d68d9b02399d8c5b5366c6c6cd636609b36368dad82e674c43599b3b0d985ce398e71c366c6cd8738d9b026cd9b0ba6673391b36366c366cd811cec668b9726cd8d8d9b1b04e6cd87316d4d9c6c6cd68d9820d95a6d2b46ace5686ab4d56a36569b2b40
  decide +kernel

theorem part_llrlrrrllrllrlrrrrrrrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrllrllrlrrrrrrrrll part_llrlrrrllrllrlrrrrrrrrlr

theorem part_llrlrrrllrllrlrrrrrrrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7652d6cb644e5a6b63639c16ce336c6366c6cd86cd8d82369b2d2e6ccd910d9d4b56cb911b36836695a9b4d8ad46ab4d66b15a86ab4e55ca35a6b4ad40db2972cd66c6b226d8cd98d9b1b1b36360b66c746cd8e1b36366c359b1b046e4db2d916b4d99a6b421b5a6c6c8e59ad36359b03366ea906acd58d66ac359ab1acd580
  decide +kernel

theorem part_llrlrrrllrllrlrrrrrrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrllrllrlrrrrrrrrl part_llrlrrrllrllrlrrrrrrrrr

theorem part_llrlrrrllrllrlrrrrrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrllrllrlrrrrrrrl part_llrlrrrllrllrlrrrrrrrr

theorem part_llrlrrrllrllrlrrrrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrllrllrlrrrrrrl part_llrlrrrllrllrlrrrrrrr

theorem part_llrlrrrllrllrlrrrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.r (by decide +kernel) part_llrlrrrllrllrlrrrrrl part_llrlrrrllrllrlrrrrrr

theorem part_llrlrrrllrllrlrrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r (by decide +kernel) part_llrlrrrllrllrlrrrrl part_llrlrrrllrllrlrrrrr

theorem part_llrlrrrllrllrlrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r (by decide +kernel) part_llrlrrrllrllrlrrrl part_llrlrrrllrllrlrrrr

theorem part_llrlrrrllrllrlrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r (by decide +kernel) part_llrlrrrllrllrlrrl part_llrlrrrllrllrlrrr

theorem part_llrlrrrllrllrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r (by decide +kernel) part_llrlrrrllrllrlrl part_llrlrrrllrllrlrr

theorem part_llrlrrrllrllrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l (by decide +kernel) part_llrlrrrllrllrll part_llrlrrrllrllrlr

theorem part_llrlrrrllrllrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6ab4d56a36569b4ad0da9ad51acb5690
  decide +kernel

theorem part_llrlrrrllrllrrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ce34d2d6cd86b59b074e86b4e71a738d83cba41b633b18748d96c9aa6ad96c6b4635b2d8d688d5cce74366c3b11ad9ce1b361d883a9d1b1b993a8390d96d6466d68e5b360d6cc6b6702da9b33584e65c86ad3b199753233b16b64db5235b06b99e0758b65c9acb6ce11b2e5a0db3816cdc36366c6cc359c2e97272761b38cb59ad84e5c8d726e41b311e4ce98b666b1b8d8e35840
  decide +kernel

theorem part_llrlrrrllrllrrrrlll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b362d9b1365b3623a5ad89b90d5a6b66c46ce2d9b1396b620e2d9b169ad8b46b62d35ad21ad366c5a366c5a6b62d064d96b626e45ae9326b66c4eb88b65ad89e445ad8b4dd237498d9b169b4b46d2d374828e96b6279179326b4b66c4d6b48b5b27116d2d3748e98d9b169b4b46b5a4e829cad374996a2e999cb4e8e450e9e51d9b13b3886ce9d06ccec16b4d9b168d9b169ad8b66c435cc9ad1ad366c5a0d9b309e53a3ae2790d9d30dc2d9b169ad8b46b62d35b486b4e568d9b169ae2d9b10711ad69396b48d9c39d646cd838b5a5a6b4b46d3a1b4d6968d9b419396b62791793276713ae22d6d27116d2d3748e98d9b169b4b5b11ad693a0a0
  decide +kernel

theorem part_llrlrrrllrllrrrrllr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6ae9976713c89b2d9135b2ea70d5b2235a6c65ae932d63a9d174c89b3632d66c74b4d843a5d46cb64cb65b190
  decide +kernel

theorem part_llrlrrrllrllrrrrll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.l.l (by decide +kernel) part_llrlrrrllrllrrrrlll part_llrlrrrllrllrrrrllr

theorem part_llrlrrrllrllrrrrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1aae747386ce61b38ec1395d4e8eb27590d9b0e6708d96996cd8d8e70c9b2d632d6a6b6916ce273a2d9b110ea5d49acb66c6690d9aad1b361b36366c1cce705b35a366c366c6cd8367309b362d371b16cd88d696cd89b92d9b10d69ab46d3596cd8835b0b5a6cd8b46cd2d35b1686b535a369b34b41b446cd8db0d9b1b0cb66c6cd86cd8d864d6b49cb5a46ce1b35ad2366c15ad2d35a5a369d0d9ad2d1b36828738d8dc3671c366c6c6d86b4d366839d1b386ce706cd8ec1b35a366d0d96cd83699b380b95a5b339326cd8db0e71b0da2d9b1b361b36361c40
  decide +kernel

theorem part_llrlrrrllrllrrrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.l (by decide +kernel) part_llrlrrrllrllrrrrll part_llrlrrrllrllrrrrlr

theorem part_llrlrrrllrllrrrrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b54ea35ad8cc9db2710e9c5d4e83a674e86cb61d89b99d88dad0b696d4d6c26cd8b710da6c5b676236b42366c6cd81b3a6366c34d6c9ab46ce2d365a1b38b5b26b41ada05d3b32356cd89ad9b10e9c74f28366760f17326cd8b46cd8b4d9b1686cd6ac6c39ce0b96a6cd8b41ad983cc9d46d9b13c86cf29d06c6cd8b4d6c5a35b169cb5b10d6a732d1b362d35b1683826ad8cb9c5b389ce2e711b630da65ce2e9d0d97323b10b66c6d8726d7236d0b5cd89b32e439c5b5a4ec8366c6cd81b363a34d6c9b4732d356cd88738ba741b34d9b010
  decide +kernel

theorem part_llrlrrrllrllrrrrrrll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36368d96c9ac366c6c6ce2d69b439720d6d9386b5b2702e67386c7626d9b0d8e71b361b9c06ce635b0ec4d9b3935c85ba4e5cd621cbb11ce366c35b804
  decide +kernel

theorem part_llrlrrrllrllrrrrrrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ce2da743b174e836c635a6e363671b06cd9b1b61b363b016b66399a7363435cc7334d9c39d1b361b3b009b366c6b90b6ccd984738d9b0d97380e9d1d3a1b2e9c1d8c6b66c6ad1b363836b4e36c702d7625d333668e71ad86cdc09b92d6b1b36366c10dccc6d45b5b1c6d8c3733b108e9d1b361b2e7402d6d26b691b357621ce8d9d06cdc366c1b52d66b344d69b3616ae6635a69b342369d2db10dc9ace6685b3720d69ad1ad8d681ad9368e57626ad9b10e9d1d3a0d9b1cd8369b33705ab998d9b09b670ba6d11d8b99366c5a1ae4e669b86cd8d983726ad98d99b80b6b16b4d62762e7106d368d9b404
  decide +kernel

theorem part_llrlrrrllrllrrrrrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrllrllrrrrrrll part_llrlrrrllrllrrrrrrlr

theorem part_llrlrrrllrllrrrrrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b66c64db4c8b5b3636c349ad9b1c690ea745d4e88
  decide +kernel

theorem part_llrlrrrllrllrrrrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrllrllrrrrrrl part_llrlrrrllrllrrrrrrr

theorem part_llrlrrrllrllrrrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.r (by decide +kernel) part_llrlrrrllrllrrrrrl part_llrlrrrllrllrrrrrr

theorem part_llrlrrrllrllrrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r (by decide +kernel) part_llrlrrrllrllrrrrl part_llrlrrrllrllrrrrr

theorem part_llrlrrrllrllrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r (by decide +kernel) part_llrlrrrllrllrrrl part_llrlrrrllrllrrrr

theorem part_llrlrrrllrllrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.r (by decide +kernel) part_llrlrrrllrllrrl part_llrlrrrllrllrrr

theorem part_llrlrrrllrllr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r (by decide +kernel) part_llrlrrrllrllrl part_llrlrrrllrllrr

theorem part_llrlrrrllrll : start.l.l.r.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l (by decide +kernel) part_llrlrrrllrlll part_llrlrrrllrllr

theorem part_llrlrrrllrlrlll : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b3b0ad4db1b615a8d69b1b356a15a9ad36366ad42b50e656a78e2b51b36366c2b94d9b1b3615ca0
  decide +kernel

theorem part_llrlrrrllrlrllrlll : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b2d9b1b2d86399b4e2336c6c5b3a6366c3b189b4cb56c9ab510d96ad356a31b3645ad9b1ad86366ccc30e9c6d3a1ccba70731ad9368b95a9cb435b26d16b713688e1b36365b0cd996b31b32d69c186b4dc8d96d26d0d6a746b4db20dc35a9ad1cb4d1cae535a8d6a72d063a66c74ce9866b34d69a6b3086ce6365b0da6c6b64da1d336369b41c8d69ad1ccba6365cc839c6ce1cce703a71b4e8732e9c1b63b06ad6d14d728e56d29b8b435cc9b516ad66b4535b2836c1b3a6365b0e635a9b472d346d38b5a9b4181ce0
  decide +kernel

theorem part_llrlrrrllrlrllrllrll : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6b635b0
  decide +kernel

theorem part_llrlrrrllrlrllrllrlrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b39c365b0cd6c6cb6136731b2d866d35b08d5a9ad1ce2b53656a1b4da356a6ad419acd68d5a9ab509ad35a3569ad0e9d1ab535a83366c6b4d5a10d6c9b45ad936c89b64e8b5b26d911b369b4366c34d69ab51b35a1366d3a1b361a6cd5a8d9b3420
  decide +kernel

theorem part_llrlrrrllrlrllrllrlrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6d4da36c9b4369b1b4d836c70d9c6ccd626d9b1ad07399cc6cd83ad36681ad36cc8d9ad8d875a6c06cda357326af190d9b4da06cd8ec0da71b4e1d33a61ada6c4d6c8d96cd8d6c31b9c436c9c6c6b69b136c835b1d0356b26b6711b3731b136cd8d6886b5368d6a6e641b36366c3b18d9c5ad3a1cb6741b3636c0d9b1c9d38e9d0d974e0d9c0d399a6cd86cd8db05b4da366366d1b38366c26cd8d6c2da669b4e8e986e10d69ae70d86d9b1b3606b98d73069acd8e63671b61b86cd8d8367274e3a6399cc371d80d0764e3b1c3a71d30d9b16cd366c389ce2d5ad191b398dcc2d5d3319359ad1b4d886b66c6b61a366ce30d366c5b34d9b0dc26ce2d59ab5100
  decide +kernel

theorem part_llrlrrrllrlrllrllrlrrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b4d5a3671b386b6704db2e98d96c835b1b38ba636716d381b5cb036716d3626d9b1b611cce71ce1b9c136cd365b00e999d3a391b616b4ce635a6b46d38326b5a3962d5b33451b66c3562d5d33464d971b34b691b358874ce98e6730d9b1b60d69ad1ad3a1b4d8b5a6b41cd8366c6ce1ad33935a746d30e0cd674cd1b39b05b4cd35a6d1d30d89b3635b0d6cd82d5d334640eb619a76638ec61ad366c2d9ac4da6d236a6d627836731b616ad9a326b35a366c46cb4e65cc8da6c4e9ad5a00
  decide +kernel

theorem part_llrlrrrllrlrllrllrlrrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x732d66c64d6a369c5b358d26cd9b1b610d6ca6b51ccb664d6cd8836731b2d869ad4da35a9b436716b53683706cd8ce674c6cba61874cf18e99d30d9d835a6b46ccd86b64d68d66b41c366c6c6b363699acc306cd8d6c399ce1ab9872366cd8d96c0d731ae436731b361cc6b5368d6a6b436716b4da0d9d81b3634e99b4e1cce9c1b01ad8d6c0db271da70e1b538db2706cad9a6cd853996e28d6c6c5ad9a29ad8b5b10d96b635b0c6b9916ccb669b361939c5ada280
  decide +kernel

theorem part_llrlrrrllrlrllrllrlrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l.r.l.r.r.r (by decide +kernel) part_llrlrrrllrlrllrllrlrrrl part_llrlrrrllrlrllrllrlrrrr

theorem part_llrlrrrllrlrllrllrlrr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l.r.l.r.r (by decide +kernel) part_llrlrrrllrlrllrllrlrrl part_llrlrrrllrlrllrllrlrrr

theorem part_llrlrrrllrlrllrllrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l.r.l.r (by decide +kernel) part_llrlrrrllrlrllrllrlrl part_llrlrrrllrlrllrllrlrr

theorem part_llrlrrrllrlrllrllrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l.r.l (by decide +kernel) part_llrlrrrllrlrllrllrll part_llrlrrrllrlrllrllrlr
