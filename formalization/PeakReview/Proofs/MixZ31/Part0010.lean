module

public import PeakReview.Proofs.MixZ31.Part0009

/-! Mixed root zero, proposed leaf ranks 28634844 through 28656983. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrrrrrlllrlll : start.l.r.r.r.r.r.r.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad368b5a9ad0d9b15ad3688d6c9ad16b4da26cdb0dc2b71b1435a9ad46b4da1ab5356a356a6ad41ab5356a356a6b50d726b45ad35a20da6d1b361b4d8b69b41ab535a8d69ad0d69ad16d36886cd8d9b0d69ad1b360d69ad1b4d86ad4d5a8d6a6b40366c6c6cda39c366c1ad361cda370d9b0da6c6d39b40d69b06cd371b1b360d9b46e0d9b1b31b6366c39b60e71b07363606cd8b69b0d9b16cd88b66c6c6cdb0d9b064d5a9ab51ad4d6a1b362b5a6b446b4d68b5a6d139b1b856cd8a034
  decide +kernel

theorem part_lrrrrrrrlllrllr : start.l.r.r.r.r.r.r.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c35a6b46cd835a9ad1b361ad368b5a9ad0366c6cd86d368d9b06d36366c356a6b51ad35a036c6c6cd8db06cd8d9b0da6c6cd81b3636c366c6cd8366c6cd86cd8d9b00d99b36361b26cd8d8d9b86cd8391ab535a8d69ad0d9b16ad4d6a0d5a9ad46ad4d5a86e370b66c506cd8d68d6972366c5b26cd8ad9b10d9b1b361ab64d86b535a8d9b0d5a9ab51ad4d6a00e4
  decide +kernel

theorem part_lrrrrrrrlllrll : start.l.r.r.r.r.r.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.r.l.l (by decide +kernel) part_lrrrrrrrlllrlll part_lrrrrrrrlllrllr

theorem part_lrrrrrrrlllrlr : start.l.r.r.r.r.r.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd8b64d95b28d9c5b26cd8b644d9b1b361b362d9b06b535a369b0d9b15b3620d9b1b2e46cb9b0d9b16c86cd8d9b1b0d9b1b61b36366c03666cd8d86cc6cd8d8d9b1b360d986b366c6c371c3666c6cd8d9b06d381cce62b666cd8d8535c9a6cb6366c5b220d3671b1b36366c1a67368dc3670d69b46cdc0d931ab671b0d9b1ae0d9b1b1b34e6c366c1c986cd8e636716c8b66c5cc9b362d9b118d69b46cd86d362d9c46d36366c366c5b4d8306d36366c369b1b4d834cda9b46d361ad4d68d6a6d0698d9b1b1b36c366c1ae4da1b34db0d9b0da6e1b4d8371b10e66c6cd8e6199b3636635a6d1b360e4c6ad9b1b0d69b0d9b1b1b36366c1a6068
  decide +kernel

theorem part_lrrrrrrrlllrl : start.l.r.r.r.r.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.r.l (by decide +kernel) part_lrrrrrrrlllrll part_lrrrrrrrlllrlr

theorem part_lrrrrrrrlllrrll : start.l.r.r.r.r.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6e3636636c6cd873687368d836c6b61b360db1b361cda1ba361cd8e70dc6d35b01adb0d683999ba3636706b6366c366d06e3636635b1b361cdb07368d836c6b61cd80e669b8d8d9b06cda3706e3636635b1b361b36c1cdb0dc0d9b1b81ad4d6a356a6b50d726b46b535a835ca6b51ab5356a1b4db0dc335b49ad1039c6d8d9b06d35b0e6d06ce639b0e6c7381ae4d686d39a39c39b1ce0d99b29ccda61b36639b035a6d07368d8d9c39c6d8d6c1b4d6c39b40d9b1b361ae435b1b361b4db0736c3707398e70e71ad8d9b01cb64d681b8d8d98d9b4d6c1cda370396c9ad0d6c6cd8736c1cda361cd8e70e71b072e4d6836669cdb0dc366c1b6366c366d07368d8d9c39c6d8d6c1b4d6c37036c6b61ad00c
  decide +kernel

theorem part_lrrrrrrrlllrrlr : start.l.r.r.r.r.r.r.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad35a35a6d0e6c6e16cd88e6d1b19b3631b6366c39b4339b46e1835a6b46d361ae4d68d69ad06b4d68d69ad0e6d86e19ae4d680da9b46d361ad35a35a9b506ad4d6a35a9ad0dc6c5ab535a81b4d8d9b360d69b46b4da0da9b46b4da1ad35a356a6d40371b1b31b369b60e6d1b81b368dc1b635b0e6d0dc6c39b1ce1b369ad80d6c6d06ce34e6d86e1b360db1b61cd8371b1b386cda6b60da6d86e06d36c39c06ccd371b1b360e71b0dc6c6cc6cd9b60db1b81b8d83666cd8d986cda3706cd8d8e6d86e1b360e6c6c034
  decide +kernel

theorem part_lrrrrrrrlllrrl : start.l.r.r.r.r.r.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.r.r.l (by decide +kernel) part_lrrrrrrrlllrrll part_lrrrrrrrlllrrlr

theorem part_lrrrrrrrlllrrrl : start.l.r.r.r.r.r.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x73639c371b0d9aa6ce61cd4e7035a6d0d99b29ce61ce539c1ad8cd53699ad8c3666a9b36606c98da6b61b86e361cd8e70d9cdb01b2d935a1ce39c35b1b361cda0e66d31cda1cd8e70396c9ad039b46e1b386cd8d9b81cb935a1cd370da69b68366a7361cd39c0d9c31b334e6d1b86cd8365b26b439b61b86ce1ce36369ad86da06cb64d680d5a9ad91ab535a1ad4d6a35a9ad059ab535a5a8d5a9b2d4356a6b51ab5365a82c6ce639b0e6c738356a6b646b5366c0da6c3699aa7335a61ccd539cc1acb53696cd88d96a72d90661ad4da366c35a9ad1ad36833356a6b51ab539a86ad4d6a356a6b5066366c7368dc1ad39c366c1ad361cd8e70e71b835a9b361ad4e6c0e4c0c
  decide +kernel

theorem part_lrrrrrrrlllrrrr : start.l.r.r.r.r.r.r.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8e6366c6e360d69b43673686d8d86d8e70d9b06b4da0d99b8d8d9c1b36c39c1b8d8d98d9b36c1cda360d9b46b40d99b36361b8d86cd8e6366c6cd835a6c1ad99b0e71b0e669b8d8d9c1ce360369b1b361ad4d68da6d06c9ad4d68d6a6c35a6b46b4d682c6ce6d0dc6c369b1b360d69b0e6c7386cd86b4d68da6c1b4d81b36366c366c6cd8366366c6cd86b4da369b06a3671b1b36366c1ad361b636366c366c6cdc0d69b00c
  decide +kernel

theorem part_lrrrrrrrlllrrr : start.l.r.r.r.r.r.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.r.r.r (by decide +kernel) part_lrrrrrrrlllrrrl part_lrrrrrrrlllrrrr

theorem part_lrrrrrrrlllrr : start.l.r.r.r.r.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.r.r (by decide +kernel) part_lrrrrrrrlllrrl part_lrrrrrrrlllrrr

theorem part_lrrrrrrrlllr : start.l.r.r.r.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.r (by decide +kernel) part_lrrrrrrrlllrl part_lrrrrrrrlllrr

theorem part_lrrrrrrrlll : start.l.r.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l (by decide +kernel) part_lrrrrrrrllll part_lrrrrrrrlllr

theorem part_lrrrrrrrllrll : start.l.r.r.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1e8cce666c9ccd36cd8706d4d73341d30d6ce346e8cce71b86e3c073e3306e8c739c7386cd86b4e6c366e036cc6b58e70e71ce0d9b46cd86d39a03b8cce71ce1b36074e71b87368e1ad639c39a73803cad9b186d9b8731b3639b01b99356e3639803e8c9adb8cc72ce71b86e8c1ba86e8c0
  decide +kernel

theorem part_lrrrrrrrllrlrl : start.l.r.r.r.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ba8cd374669cf0e70e71b81ce39d839d1c3d16cd8d9b0d9b1b36078ec39c06dc6635738e74374606d998d738e7437183740d74d6c370f1873b0cd3b4766c1cf0738dd01cfa2c1cfa330e1d4ed1b5b073b0738dc1b4d635b1b360dad874d9b036c7361d8ed00d73d83c3d11d366c35b1b360ecd874d9b03b474d9b078ed0366c6c6cd8b86b6366c366c6cd81b4d9a366c70e6b61d8d9b003cec334f1d873c1ce39d8074f1d874db074d6c387368da6b60ec6db03c6d873c00dcdb0e34e71ce1ce39d01e539c74d6c1d36c3c1acd639b0e6c73806b9d19a39673c3a6d839b61c00
  decide +kernel

theorem part_lrrrrrrrllrlrrllll : start.l.r.r.r.r.r.r.r.l.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b3339c6f0738359ac6cd61cd4e706ad4d66b0d6a6ad6039da1b8731cf0ed1d6c0d9bc06acd96359b2c359ac6b35835b26b51b361b4d68d9b00f29ce39c39c6e0d9ac7361cd8e701ae7a1b1b30e6c6ac78e6c1cda39e06b3658d66ac359ac6ce600
  decide +kernel

theorem part_lrrrrrrrllrlrrlllr : start.l.r.r.r.r.r.r.r.l.l.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x75b0ecd83c75b03c7a1b0dc6da1d35b0d69b360763c3c75b00d966b2c6acd961acd58d66b06ad935b2366c35a9ad1b36036d1ad6c1b66c3a6cd81d6c36d0f475b01b636d8355b46ccb5b03b1b686d9b0db406cd2d9b1356cd2366b4365b3626b646cd836696cd89b2d9b11b361b2d9a4d6c8d9b00dd199e8eb60de83786c1b4d8d9639b1b4d60d9cd878db03566cb1ab36586b358e66b01e8eb60dc3718e9b361ad8d9b075b0e9b36075b0e9b360f1ec036659b362c6b6366c366c586acd658e6b1ad8d9b01acb66c4d6c8d9b343659b32c6cb359600
  decide +kernel

theorem part_lrrrrrrrllrlrrlll : start.l.r.r.r.r.r.r.r.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.r.l.r.r.l.l.l (by decide +kernel) part_lrrrrrrrllrlrrllll part_lrrrrrrrllrlrrlllr

theorem part_lrrrrrrrllrlrrllr : start.l.r.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ade1c68db1d35878ed073b0e706acd9639b1b2c366b1ce6c037199d6c3b360e7b039ec1b06cd2cd9b170e9b361ad8b839ac6b2c768e9b360366c59b362c6ccb366c586cb366963659acb00dce374374639cd873c1ce3701dd198ec735b073b073c3a6d81ab3658db474d6c0db1ac73b0039b8dd0f18e69ce1b8dc06d998e6c738738e741acd6366b0d6b1cd806b71b8730e6d871a763ad839e0e71ba00
  decide +kernel

theorem part_lrrrrrrrllrlrrll : start.l.r.r.r.r.r.r.r.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.r.l.r.r.l.l (by decide +kernel) part_lrrrrrrrllrlrrlll part_lrrrrrrrllrlrrllr

theorem part_lrrrrrrrllrlrrlr : start.l.r.r.r.r.r.r.r.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6af64765cd8e074db330730
  decide +kernel

theorem part_lrrrrrrrllrlrrl : start.l.r.r.r.r.r.r.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.r.l.r.r.l (by decide +kernel) part_lrrrrrrrllrlrrll part_lrrrrrrrllrlrrlr

theorem part_lrrrrrrrllrlrrr : start.l.r.r.r.r.r.r.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7c537368e34da6e1b3701f46639c6e1b8f06b539b0e69b806b9d1c68f199ce370dc701b666396738dc3660dd41cae71b1b30d9ac7361cd8e706ad4d9ac35a9ad80de1b1c9d8eb43c76839e1b81acd6366b0d5ac7360d5a9acd61ab5356b00e9ce39c371b0d9b1cd873639c06b7871c8d9cc73c1ce39c1acd636730d9ac73600e9b370d9b0da6c6c1b6718e6c7386e3706ad4d9a8d69b601d999b36360e9b8dd0dc639a7386e37000
  decide +kernel

theorem part_lrrrrrrrllrlrr : start.l.r.r.r.r.r.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.r.l.r.r (by decide +kernel) part_lrrrrrrrllrlrrl part_lrrrrrrrllrlrrr

theorem part_lrrrrrrrllrlr : start.l.r.r.r.r.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.r.l.r (by decide +kernel) part_lrrrrrrrllrlrl part_lrrrrrrrllrlrr

theorem part_lrrrrrrrllrl : start.l.r.r.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.r.l (by decide +kernel) part_lrrrrrrrllrll part_lrrrrrrrllrlr

theorem part_lrrrrrrrllrr : start.l.r.r.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6e9b74661c68de5199e8cce7686e1cdb0e0f1d6c1b8736c387a3366c6b1b36366c0ed1d9b073c03a9aec6b61ba1e8c0e9ae9ad87a1c8780de43e44
  decide +kernel

theorem part_lrrrrrrrllr : start.l.r.r.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.r (by decide +kernel) part_lrrrrrrrllrl part_lrrrrrrrllrr

theorem part_lrrrrrrrll : start.l.r.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l (by decide +kernel) part_lrrrrrrrlll part_lrrrrrrrllr

theorem part_lrrrrrrrlrll : start.l.r.r.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d8da70cd9b1b1ad361a35a6b46cd61b4da366d066b35a366c35a6b46d35a0d0d9b1b1ad3866cd8d9b0d69b0d43671a59b4da35a8da709aad950b66d386c6b8d86b26cd8d35a6d1b0e71b1a1b370e71b4d835c6b46cd7036c6c3674e1b361b8dc369c6b63681ce39c366c06ce70d98d9b1b0d935b1a6e36361ce36341ad35a365b2356c9b434d9d1ccda1b33b06cb6635a1b23655b2b413956ac55cab568a8
  decide +kernel

theorem part_lrrrrrrrlrlrl : start.l.r.r.r.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ce38d58e71c6cc3716b46cada46cd8e6c39726ce40dc71ac738e3660dc66cc66ccd98d46ab50b9c71b31b363636706cd8e6c366b46cd8366c6cd86cd68d9b01ce38d98e6c6c6b6381ad35a4d6a36c5ca3569ab46ad1b2d9358395b2868
  decide +kernel

theorem part_lrrrrrrrlrlrrl : start.l.r.r.r.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36363670d9b1b361ad35a366c0d9b1b46d361b36366c35a6b46cd80d9b1b1b386cd8d8d9c0d9b1b1ad3869b8cd9c3591b2b650cd69b46cd86cd8b5a6b41ad35a35a6d0dc6c5b3621b4d8d9b0d69ad1ad35a0d69ad1b4d86b935a35a6b406cd8d9b0d9b1b360d69b46cd86b4d68d69b40d9b1b361b36366c1b4d8d9b0d69ad1ad36806cd8d8e6c7386cd8366371b1b361b363673606cc3666c738d8d9b0738d86cd8d98db1ad8736c1ce360dc703666cd8c69b3636371b1b360d1ad35a35a366c5b435a6b46b4d68738dc2d9b1018
  decide +kernel

theorem part_lrrrrrrrlrlrrr : start.l.r.r.r.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d8e58d96cd86d8b64366c6c6ce1b36366c36c5b36039c71b31ce38d9839b1c6ce1a6ccd98d91ab50cd99b36361b31b3636366c6cd83661ad99b0dc70d9a6cd8d986ce06cd8d9b0d9728d95b26cd8b650d9b1ad86cd8d9b06b4da366c366c5b4da01b363670d9b1b360d9366c6cd86d36366c1b23666c6cd8d9b0738d86cd8d9c366c6cd8371b03666cc69b3636366c6cd83646ad98d4d9b1b36366c1b3018
  decide +kernel

theorem part_lrrrrrrrlrlrr : start.l.r.r.r.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.r.l.r.r (by decide +kernel) part_lrrrrrrrlrlrrl part_lrrrrrrrlrlrrr

theorem part_lrrrrrrrlrlr : start.l.r.r.r.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.r.l.r (by decide +kernel) part_lrrrrrrrlrlrl part_lrrrrrrrlrlrr

theorem part_lrrrrrrrlrl : start.l.r.r.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.r.l (by decide +kernel) part_lrrrrrrrlrll part_lrrrrrrrlrlr

theorem part_lrrrrrrrlrr : start.l.r.r.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1d2ea672d9cc6d0f21c9d998e71b386cd86cb5a35836ce636639c7386c0d95a86b96e370d1d1a1b0
  decide +kernel

theorem part_lrrrrrrrlr : start.l.r.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.r (by decide +kernel) part_lrrrrrrrlrl part_lrrrrrrrlrr

theorem part_lrrrrrrrl : start.l.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l (by decide +kernel) part_lrrrrrrrll part_lrrrrrrrlr

theorem part_lrrrrrrrrllll : start.l.r.r.r.r.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1ab564d5738c8db0d96d270e5b271b30b5a6b45b2d935a2738d8b59a9ad11b361ad32d69ad13665ad35a236c1ab5a64d5ad32366c356ac9ab5646d81366c695b8dc366c29b3635b0d98ad9b1b361b8dc1472b671a2cd99a6cd8d98586b4b356cd1635aa85b3639b0d9b0b666cc6cd84d9b1b361b8dc16d35a369b4366c6cd82366c39b1b61b385b3398d9a26cd8d9b0dc6e0b69b46d3686cd8d9b046b60d996b4d26cd8d8b66c73846cd61acb5a64d9b1a5b3639c2366c08
  decide +kernel

theorem part_lrrrrrrrrlllr : start.l.r.r.r.r.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b32d69a939c696cd8d88d9b0d96b4c9cccb671a46cd835a9ad46cd86b535a8d9b02d69ad16cb64d689b36362d66b1ad11b35a1ad35a2d96c9ad13671b16b358d688d9ad06acb5a6b44d65ad32366c365ad326cb5a646cd81366c73859b8db0e6c2c6cd8d9b0d9b0b366c6cd86cdc161b3639c2b71b86cd858d9b1b361b3615b36366c371b82c1b32cd9c58e71b16738d8b0d959b32c7334b366c6c5816d8e6c366c2d99b31b3584d9ad1b35a1b3705b358d9ad0dc6d82366b0e6c6cd86cd85b3366399cc26cd68d9ad0dc6e0b69ad1b4d68736366c11b358366c5ad35a2738d8b66c6c46cd61b34b5a6b44d9b1b16cd8d88d9ac08
  decide +kernel

theorem part_lrrrrrrrrlll : start.l.r.r.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.r.l.l.l (by decide +kernel) part_lrrrrrrrrllll part_lrrrrrrrrlllr

theorem part_lrrrrrrrrllrll : start.l.r.r.r.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b33671b0cb66c6c6d36366c1a635b31b387334d9b1cc330d7315b3399b0a6cce5c2d96c6cb644366c731cd8e6c15ad368da6c366c6cd829ccd8d9b1ce0d366c6cd86d36369b0661b33662b9c6c6cd8d85399b256ccd9b1b0a0cda6c6cd86b5368da6c1b266b535a35a6d0d5a9ad46b535a0d98c6cd8d8da6c6cd8364cda731b8d86b5368da6c1b3861b3366c6c34cd9b1cc6b4da366c1b318d99b38d8666cd8d8da6c6cd839306b4da35a6d0da6d1b360b69b471b4d8e1b38e39c618da6c6cd86d36366c19ad4d68d6a6d0d69ad1ad35a0c366cc369b1b361b36366c199ad35a369b4366b46cda0cc6cd8d8da6c6cd834cda6c6cd86b4da369b069818
  decide +kernel

theorem part_lrrrrrrrrllrlr : start.l.r.r.r.r.r.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b363636c6d82b66d1b361b3636c16399a6cd8d865b4d8d9c369b46cd834c35cc56ccdc70cc6b662b666ce36190d9c696b4d689cd8dc3670b66c6cd86e37046d86ab59a9366697363636708db03366c6cd86cd8e6c1a738d8e66c39c6c7338346b4da366c366d1b360d98d6a6b51ad35a1b4d68d9ad06cc1b366c1cd8d8dc6c34d9c6b86ce35868e666cd8d86cc6cda366c366c6cd83660d9b3606ccd4d5a2e71c7331b2d91366c6cd86d8dc173363670d9c6b82366cd0d69ad16cb5365a89cd8db0d9c2d9b1b361b637046cd818
  decide +kernel

theorem part_lrrrrrrrrllrl : start.l.r.r.r.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.r.l.l.r.l (by decide +kernel) part_lrrrrrrrrllrll part_lrrrrrrrrllrlr

theorem part_lrrrrrrrrllrrll : start.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ad94d5aa356a9ab54356a6ad46ad4d5a834cd95b29aad946cad94d56ca1aad94d5aa356ca6ad50698d56ca6cd986cd4e706ad4d96b2356a6b981a66cad94d6c66ca3657329ccd94355b29b362d51ab653666a83930d5aa7351ad4da1ab535a8d6a6b50699aad94d56ca356ca6b650d5aa6ad46ad4d5a83931b4dc369b60d6a6d86d360d93395b29ce51ad4e686ad5399aa356a9cd41b318356a6b51ad4d6a1b4da369b416b64d68d8d6a6d1b0da71c6d363826b535b235a9ad0d69ad1ad35a0b56a6b51ab5365a86b535a8d6a6b5046cd9c1ad4d68d69ad0da6d1b4da0b5a6d1b1ad368d86d38d8da71c135a6b46b4da1ad35a369ad05ab5356a356a6b50d6a6b46b4d682366ce02
  decide +kernel

theorem part_lrrrrrrrrllrrlr : start.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6b536366c35a6b46d36833356a6b51ab536a1ab535a8d6a6b5066366c6e361b4d8d9b06b4d873639c366c35a9ad1ad4d834c366c731b4d8d9b0699b4d8da6c35a6d1ad36834c7334d9b1b3835a6c366c6ce1b36366c1ad36035a6b46b4da1b36366c15ad4d6a35a6b4366d1b4da0b1ad35a369b4369ad1b4da0b35a9ad1ad4d686b4d68d69ad0586b4da369b4366c6cd82b5a6b46b4d686cda366d058d9b1b361b4d8da6c166b4da369b0d69ad1ad360b02
  decide +kernel

theorem part_lrrrrrrrrllrrl : start.l.r.r.r.r.r.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.r.l.l.r.r.l (by decide +kernel) part_lrrrrrrrrllrrll part_lrrrrrrrrllrrlr

theorem part_lrrrrrrrrllrrrl : start.l.r.r.r.r.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cda36c366c6c3671b1b38d83369ad46b61b4da35b06d368d8da6c6c18d5a9ab51ab535a86ad4d6a35a6b5069b2cd96359ab0d56cb1ab658355b29ab51ab54d5a8343666cd8d839c6c738d87336399c1a6cd8db0d9c6d8366c6c6ce360d1ad4d6a35a9ad0d69ad1b4d6834d5b29ab561ab54d5a86b5356a35a6ad41c86ccd69b03671b386ccd985b4e8e369c6c3666cc26d368d9b439b1b360b66c6c738d86ccd9c11b35a1b38d9c365b22d9c71b38e1b33644d9b46cd873636c1738d8e71b0d9c6ce08d9ad02
  decide +kernel

theorem part_lrrrrrrrrllrrrr : start.l.r.r.r.r.r.r.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad35a369ad0d9b46cd82d9b46c6cd8e1ce38dc704d69b46b4da1b4da369b066ad4d6a35a9ad435a9ad1ad35a0c366cc366d1b361b3639b05ce38dc63666cc31b4d8d9b0d9b1b360cd69ad1ad3686b4d68da6d0686cd98371b86ce16ccd98d9a26cd8d9b0d9b0b69b46cda1b8db046cd86e36398b666cc6b44e6c7361b3616cda366d0e6c6e08d9b02
  decide +kernel

theorem part_lrrrrrrrrllrrr : start.l.r.r.r.r.r.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.r.l.l.r.r.r (by decide +kernel) part_lrrrrrrrrllrrrl part_lrrrrrrrrllrrrr

theorem part_lrrrrrrrrllrr : start.l.r.r.r.r.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.r.l.l.r.r (by decide +kernel) part_lrrrrrrrrllrrl part_lrrrrrrrrllrrr

theorem part_lrrrrrrrrllr : start.l.r.r.r.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.r.l.l.r (by decide +kernel) part_lrrrrrrrrllrl part_lrrrrrrrrllrr

theorem part_lrrrrrrrrll : start.l.r.r.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.r.l.l (by decide +kernel) part_lrrrrrrrrlll part_lrrrrrrrrllr

theorem part_lrrrrrrrrlrll : start.l.r.r.r.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1eb51cd68758f33581db0e1d6cd0d9b436d686d836740f99b1ccd86c3b3639c366c6ce0d683b3365a1e71b1b38d86b40eb4759ac1e8ecd603b3639c39c6c368766d1b361b368d9b06b607671cc738d86c36cd8d9b0da6c6cd835b01d97263b63366383b3531d9a6cd87003ad93719e383a6b671a0dc3c72b99a86d99c9b8d8d9c073a81cecd8d8db1b074d9b1cd8733635c076719b370d9c0dce370d9e0d9ad1b39c01e8f2e60da6ad9b1c06d366b0d9c6e38365cce1ad39686d8e39c0e9b36366c39b1cd81ad98d9b361b361b36c35b600eb51d6c35a1db19b8c3cd8dc371b000
  decide +kernel

theorem part_lrrrrrrrrlrlrllll : start.l.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6b4d8da70d6a6c6b4d8366731cce60d6b4c6d1b361b38d872d9b18e72371b836c6c6ce06b64da369b0d6a6d1ad380e6c6c6ce361acd686d370da6c36a6c6d360e6731cce60399cc6cd8d9b0e66d81cce6366c6cd86ccdb01b3636c367386d8356a6ad46b4d5a86d68e366b40d9b86d86ce70db81ab5356a35a6ad436b471b356a00e99a6d38e61ccd399a1b3636c371c1ad368da70d69b46b4da0d9c731b38e60db61b361b8f01b8cdb1b0d9b1b361b35a1cd8db0d9b603a6c6c6d38e61ccd399c8738d9b4367360db1b361b39c00
  decide +kernel

theorem part_lrrrrrrrrlrlrlllr : start.l.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b4e34da6c74c399c9cce439c6d368738d9b06d8d9ad0e71ce035a6d1b4e1ad368d69b41b38d98da71b381d368e6c9cd90e71b36836c6cd5aa1b366c0366c69ce3d1d68366c1b2cd9b163a6c6cd2c359b2c74e6c0d96cd26b646cd86b356359b2c078eb43d1d6c0d9b0d9b8766c36b981b4e7680d9b16cd8c6cb66c4738d9b06cd2cd9a58d659b362c1b32d9a4d9a5b362366cd8356a9ab6691b39c00d6b1cd8d9b0d9cc399b361b36c072b69c68e5a733439c7386ce70738e70d9ce01e4e6c738738dc1b36366b0da7380d73631acd58db1cb0d9b1cec0da6d46cd86cd8d9ac00
  decide +kernel

theorem part_lrrrrrrrrlrlrlll : start.l.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l (by decide +kernel) part_lrrrrrrrrlrlrllll part_lrrrrrrrrlrlrlllr

theorem part_lrrrrrrrrlrlrllr : start.l.r.r.r.r.r.r.r.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b3d1f20cf2d61d7630756ce343b38cda6c6ce01bc0
  decide +kernel

theorem part_lrrrrrrrrlrlrll : start.l.r.r.r.r.r.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.r.l.r.l.r.l.l (by decide +kernel) part_lrrrrrrrrlrlrlll part_lrrrrrrrrlrlrllr
